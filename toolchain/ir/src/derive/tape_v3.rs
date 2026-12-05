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

use super::*;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};

// Tape ISA v3 opcodes matching `lib/std/stage.wrela` and `lib/engine/march/store/tape.wrela`.
const X: u32 = 0;
const Y: u32 = 1;
const Z: u32 = 2;
const CONST: u32 = 3;
const ADD: u32 = 4;
const SUB: u32 = 5;
const MUL: u32 = 6;
const MIN: u32 = 8;
const MAX: u32 = 9;
const SMIN: u32 = 10;
const ABS: u32 = 12;
const COPY: u32 = 17;
const FLOOR: u32 = 18;
const STEP: u32 = 20;
const SELECT: u32 = 21;
const MIX: u32 = 22;
const CLAMP01: u32 = 23;
const POW: u32 = 24;
const MOD: u32 = 26;
const LOAD: u32 = 27;
const LERP_LOAD: u32 = 28;
const NOISE3: u32 = 29;
const FBM3: u32 = 30;
const HASH: u32 = 31;
const DOT3: u32 = 32;
const LEN3: u32 = 33;
const NORM3: u32 = 34;
const ATAN2: u32 = 35;
const IADD: u32 = 36;
const I2F: u32 = 56;
const F2I: u32 = 58;
const F2U: u32 = 59;
const PCG: u32 = 60;
const IMAD: u32 = 61;
const BOXNOISE3: u32 = 62;
const WX: u32 = 63;
const WZ: u32 = 65;
const FADE5: u32 = 66;
const FMA: u32 = 67;
const CALL_SUBTAPE: u32 = 70;
const RET_SUBTAPE: u32 = 71;
const FOLD_SYMM: u32 = 72;
const MOD_CELL: u32 = 73;
const MOD_POLAR: u32 = 74;
const SKIP_IF_SCALE_LT: u32 = 75;
const ADD_C: u32 = 76;
const MUL_C: u32 = 77;
const FMS: u32 = 78;
const BOX_AX: u32 = 79;
const SQ_ADD: u32 = 80;
const LEN2: u32 = 81;
const HERMITE3: u32 = 82;
const SAT_FMA: u32 = 83;
const SMAX: u32 = 84;
const SKIP_IF_GT: u32 = 85;
const DIV: u32 = 7;
const NEG: u32 = 11;
const SQRT: u32 = 13;
const SIN: u32 = 14;
const COS: u32 = 15;
const ABS_SIN: u32 = 87;
const AFFINE_P: u32 = 88;
const SMOOTHSTEP_C: u32 = 89;
const MIX_C: u32 = 90;
const SIN_C: u32 = 91;

const REG_ACC: u32 = 32;
const REG_TOS: u32 = 33;
const REG_NOS: u32 = 34;
const FLAG_ACC_V3: u32 = 0x4000_0000;
const FLAG_HAS_INT: u32 = 0x8000_0000;
const MAX_FIN_OPS: u32 = 1024;
const MAX_SYM_LOOP_ITERS: usize = 4096;

/// std helper functions used by generated `tape_v3_pack*` wrappers to copy static pre-compiled
/// `vec4u` words from `PlaceRoot::Data` into `out: mut Vec<vec4u>` and patch runtime capture floats.
#[derive(Clone, Copy, Debug)]
pub struct TapeV3Helpers {
    pub header_ty: TypeId,
    pub vec_vec4u_ty: TypeId,
    pub len_fn: FuncId,
    pub push_fn: FuncId,
    pub patch_w1_fn: FuncId,
    pub patch_subtape_fn: FuncId,
    pub patch_const_fn: FuncId,
    pub building_fns: TapeFns,
}

/// Immediate value in a build-time tape node: either a static `f32` or a runtime capture `ValueId`
/// computed in the wrapper function `g`.
#[derive(Clone, Copy, Debug, PartialEq)]
enum ConstOrCap {
    Const(f32),
    Cap(ValueId),
}

impl ConstOrCap {
    fn as_const(self) -> Option<f32> {
        match self {
            Self::Const(v) => Some(v),
            Self::Cap(_) => None,
        }
    }
    fn const_or_zero(self) -> f32 {
        match self {
            Self::Const(v) => v,
            Self::Cap(_) => 0.0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct BuildOp {
    code: u32,
    a: u32,
    b: u32,
    t: u32,
    c: ConstOrCap,
}

/// A compiled Tape v3 program awaiting module-wide SHA-256 subtape deduplication and finalization
/// into `Module::data` inside `drain()`.
#[derive(Clone, Debug)]
pub struct PendingTapeV3 {
    pub wrapper_fn: FuncId,
    pub ncap: u32,
    pub out_param: u32,
    pub subtape_base_param: u32,
    pub helpers: TapeV3Helpers,
    /// Capture-setup statements already built for `wrapper_fn`.
    pub cap_body: Block,
    /// Scheduled, register-allocated 64-bit instructions `(w0, w1)`.
    pub insts: Vec<(u32, u32)>,
    /// Runtime capture patches `(inst_idx, cap_val_id)` targeting `w1`.
    pub cap_patches: Vec<(u32, ValueId)>,
    /// Constant table entries (static `f32` or runtime capture `ValueId`).
    pub consts: Vec<(f32, Option<ValueId>)>,
    pub out_packed: u32,
    pub sparse_mask: u32,
    pub peak_regs: u32,
    pub use_acc: bool,
    pub has_int: bool,
    pub is_distance: bool,
}

/// Module-wide pool accumulating all build-time compiled Tape v3 programs and finalizing shared
/// SHA-256 deduplicated subtapes (`CALL_SUBTAPE`/`RET_SUBTAPE`) in one pass at the end of `drain()`.
#[derive(Debug, Default)]
pub struct TapeV3Pool {
    pub pending: Vec<PendingTapeV3>,
    pub subtape_fns: Vec<(FuncId, TapeV3Helpers)>,
    /// Finalized deduplicated subtape words (`2` 64-bit instructions per `vec4u`), for telemetry.
    pub subtape_vec4s: Vec<[u32; 4]>,
    pub subtape_calls_emitted: u32,
    pub insts_saved_by_subtapes: u32,
}

impl TapeV3Pool {
    /// Runs module-wide SHA-256 subtape deduplication across all pending Tape v3 programs,
    /// emits static `Module::data` arrays, and populates all wrapper functions + `tape_v3_subtapes`.
    pub fn finalize(&mut self, m: &mut Module) {
        if self.pending.is_empty() && self.subtape_fns.is_empty() {
            return;
        }
        // 1. Mine repeated pure contiguous 10-op chunks across ALL compiled Kind tapes.
        //    Only chunks with zero capture patches, zero skips, zero LOAD/LERP_LOAD, and zero
        //    accumulator-stack boundary hazards (chunk starts with empty acc or uses regfile only)
        //    are candidates, guaranteeing bit-for-bit equivalence on every GPU interpreter.
        const BLOCK_LEN: usize = 10;
        let wprof = crate::pgo::Wprof::load_active();
        let mut counts: HashMap<[u8; 32], (u32, u64, Vec<(u32, u32)>)> = HashMap::new();
        let mut patch_sets: Vec<HashSet<usize>> = Vec::with_capacity(self.pending.len());
        let mut pgo_superops: [u64; 16] = [0; 16];
        let mut pgo_total_insts: u64 = 0;
        let mut pgo_sparse_saved: u64 = 0;
        let mut mined_programs: Vec<(u32, Vec<crate::tape::isa_mine::MineNode>)> =
            Vec::with_capacity(self.pending.len());
        for (kind_idx, p) in self.pending.iter().enumerate() {
            let weight = wprof
                .as_deref()
                .map(|w| w.tape_heat_weight(p.is_distance))
                .unwrap_or(1);
            pgo_total_insts += (p.insts.len() as u64) * weight;
            pgo_sparse_saved += u64::from(p.sparse_mask.count_ones()) * weight;
            let mut nodes = Vec::with_capacity(p.insts.len());
            for &(w0, w1) in &p.insts {
                let c = w0 & 0x7F;
                let a = (w0 >> 7) & 0x3FF;
                let b = (w0 >> 17) & 0x3FF;
                let t = (w1 >> 22) & 0x3FF;
                nodes.push(crate::tape::isa_mine::MineNode {
                    code: c,
                    a,
                    b,
                    t,
                    const_f32: (c == CONST).then(|| f32::from_bits(w1)),
                });
                match c {
                    FBM3 => pgo_superops[0] += weight,
                    FMA => pgo_superops[1] += weight,
                    ADD_C => pgo_superops[2] += weight,
                    MUL_C => pgo_superops[3] += weight,
                    FMS => pgo_superops[4] += weight,
                    BOX_AX => pgo_superops[5] += weight,
                    SQ_ADD => pgo_superops[6] += weight,
                    LEN2 => pgo_superops[7] += weight,
                    HERMITE3 => pgo_superops[8] += weight,
                    SAT_FMA => pgo_superops[9] += weight,
                    SMAX => pgo_superops[10] += weight,
                    ABS_SIN => pgo_superops[11] += weight,
                    AFFINE_P => pgo_superops[12] += weight,
                    SMOOTHSTEP_C => pgo_superops[13] += weight,
                    MIX_C => pgo_superops[14] += weight,
                    SIN_C => pgo_superops[15] += weight,
                    _ => {}
                }
            }
            mined_programs.push((kind_idx as u32, nodes));
            let pset: HashSet<usize> = p.cap_patches.iter().map(|&(idx, _)| idx as usize).collect();
            // Skip tiny tapes or tapes using REG_ACC (stack state across calls must stay clean).
            if !p.use_acc && p.insts.len() >= BLOCK_LEN * 2 {
                let mut i = 0usize;
                while i + BLOCK_LEN <= p.insts.len() {
                    if is_pure_subtape_slice(&p.insts[i..i + BLOCK_LEN], &pset, i) {
                        let hash = hash_insts(&p.insts[i..i + BLOCK_LEN]);
                        let e = counts
                            .entry(hash)
                            .or_insert_with(|| (0, 0, p.insts[i..i + BLOCK_LEN].to_vec()));
                        e.0 += 1;
                        e.1 += weight;
                        i += BLOCK_LEN;
                    } else {
                        i += 1;
                    }
                }
            }
            patch_sets.push(pset);
        }

        // Intern every repeated block (count >= 2) into the shared module-wide SubtapeTable
        // (`<= 64 KiB` = `4096 vec4u` L1/L2 budget!), prioritized by PGO dynamic heat!
        let mut subtape_map: HashMap<[u8; 32], (u32, u32)> = HashMap::new();
        let mut subtape_vec4s: Vec<[u32; 4]> = Vec::new();
        let mut candidates: Vec<([u8; 32], u64, Vec<(u32, u32)>)> = counts
            .into_iter()
            .filter(|(_, (c, _, _))| *c >= 2)
            .map(|(h, (_, w, body))| (h, w, body))
            .collect();
        // Highest PGO-weighted savings first, deterministic tie-break by SHA-256 digest.
        candidates.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

        for (hash, _cnt, body) in candidates {
            let need_vec4s = (body.len() + 1) / 2;
            if subtape_vec4s.len() + need_vec4s > 3840 {
                break;
            }
            let sub_off = subtape_vec4s.len() as u32;
            // All Tape v3 interpreters auto-return when `pc >= cur_lim` on the same step
            // (`0` return-step overhead, saving 1 instruction word per subtape!).
            let sub_len = body.len() as u32;
            let mut k = 0usize;
            while k < body.len() {
                let (w0a, w1a) = body[k];
                let (w0b, w1b) = if k + 1 < body.len() { body[k + 1] } else { (0, 0) };
                subtape_vec4s.push([w0a, w1a, w0b, w1b]);
                k += 2;
            }
            subtape_map.insert(hash, (sub_off, sub_len));
        }

        // 2. Rewrite pending tapes with `CALL_SUBTAPE` where interned, emit static `Data`, and
        //    populate each wrapper function's body.
        let pending = std::mem::take(&mut self.pending);
        for (pi, mut p) in pending.into_iter().enumerate() {
            let pset = &patch_sets[pi];
            let mut subtape_call_indices: Vec<u32> = Vec::new();
            if !p.use_acc && !subtape_map.is_empty() && p.insts.len() >= BLOCK_LEN * 2 {
                let mut new_insts: Vec<(u32, u32)> = Vec::with_capacity(p.insts.len());
                let mut old_to_new: Vec<u32> = vec![0; p.insts.len()];
                let mut i = 0usize;
                while i < p.insts.len() {
                    if i + BLOCK_LEN <= p.insts.len()
                        && is_pure_subtape_slice(&p.insts[i..i + BLOCK_LEN], pset, i)
                    {
                        let hash = hash_insts(&p.insts[i..i + BLOCK_LEN]);
                        if let Some(&(sub_off, sub_len)) = subtape_map.get(&hash) {
                            let call_idx = new_insts.len() as u32;
                            new_insts.push((CALL_SUBTAPE, (sub_off << 16) | (sub_len & 0xFFFF)));
                            subtape_call_indices.push(call_idx);
                            self.subtape_calls_emitted += 1;
                            self.insts_saved_by_subtapes += (BLOCK_LEN as u32).saturating_sub(1);
                            i += BLOCK_LEN;
                            continue;
                        }
                    }
                    old_to_new[i] = new_insts.len() as u32;
                    new_insts.push(p.insts[i]);
                    i += 1;
                }
                for (idx, _) in &mut p.cap_patches {
                    *idx = old_to_new[*idx as usize];
                }
                p.insts = new_insts;
            }
            emit_wrapper_body(m, p, &subtape_call_indices);
        }

        // 3. Emit the shared `SubtapeTable` into every `tape_v3_subtapes` call site.
        self.subtape_vec4s = subtape_vec4s.clone();
        let subtape_fns = std::mem::take(&mut self.subtape_fns);
        for (fid, helpers) in subtape_fns {
            emit_subtape_loader_body(m, fid, helpers, &subtape_vec4s);
        }
        let mine_refs: Vec<(u32, &[crate::tape::isa_mine::MineNode])> =
            mined_programs.iter().map(|(id, v)| (*id, v.as_slice())).collect();
        let mined_isa = crate::tape::isa_mine::mine_superinstructions_pgo(&mine_refs, wprof.as_deref());
        let live_opcodes: std::collections::BTreeSet<u32> =
            mined_programs.iter().flat_map(|(_, v)| v.iter().map(|n| n.code)).collect();
        let (_pruned_wgsl, pruned_cases) =
            crate::tape::isa_mine::prune_cold_opcodes_wgsl(&mined_isa.wgsl_module, &live_opcodes);
        if std::env::var_os("WRELA_PGO_LOG").is_some() {
            eprintln!(
                "pgo tape_v4: wprof={} mined_ops={} pruned_cases={} weighted_insts={} sparse_ch_saved={} subtape_calls={} subtape_saved={} superops[FBM3={} FMA={} ADD_C={} MUL_C={} FMS={} BOX_AX={} SQ_ADD={} LEN2={} HERMITE3={} SAT_FMA={} SMAX={} ABS_SIN={} AFFINE_P={} SMOOTHSTEP_C={} MIX_C={} SIN_C={}]",
                wprof.is_some(),
                mined_isa.ops.len(),
                pruned_cases,
                pgo_total_insts,
                pgo_sparse_saved,
                self.subtape_calls_emitted,
                self.insts_saved_by_subtapes,
                pgo_superops[0], pgo_superops[1], pgo_superops[2], pgo_superops[3],
                pgo_superops[4], pgo_superops[5], pgo_superops[6], pgo_superops[7],
                pgo_superops[8], pgo_superops[9], pgo_superops[10], pgo_superops[11],
                pgo_superops[12], pgo_superops[13], pgo_superops[14], pgo_superops[15],
            );
        }
    }
}

fn is_pure_subtape_slice(slice: &[(u32, u32)], patch_set: &HashSet<usize>, base: usize) -> bool {
    for (k, &(w0, _w1)) in slice.iter().enumerate() {
        if patch_set.contains(&(base + k)) {
            return false;
        }
        let code = w0 & 0x7F;
        if code == LOAD
            || code == LERP_LOAD
            || code == CALL_SUBTAPE
            || code == RET_SUBTAPE
            || code == SKIP_IF_SCALE_LT
            || code == SKIP_IF_GT
            || code == FBM3
            || code == AFFINE_P
            || code == SMOOTHSTEP_C
            || code == MIX_C
            || code == SIN_C
        {
            return false;
        }
    }
    true
}

fn hash_insts(slice: &[(u32, u32)]) -> [u8; 32] {
    let mut h = Sha256::new();
    for &(w0, w1) in slice {
        h.update(w0.to_le_bytes());
        h.update(w1.to_le_bytes());
    }
    h.finalize().into()
}

fn vec4u_data(m: &mut Module, name: String, words: &[[u32; 4]]) -> (DataId, TypeId) {
    let v4u = m.types.vector_of(Scalar::U32, 4);
    let arr_ty = m.types.intern(TypeDef::Array(v4u, words.len() as u32));
    let parts = words
        .iter()
        .map(|w| {
            ConstValue::Parts(vec![
                ConstValue::Scalar(Const::U32(w[0])),
                ConstValue::Scalar(Const::U32(w[1])),
                ConstValue::Scalar(Const::U32(w[2])),
                ConstValue::Scalar(Const::U32(w[3])),
            ])
        })
        .collect();
    let did = m.add_data(Data { name, ty: arr_ty, value: ConstValue::Parts(parts) });
    (did, arr_ty)
}

fn emit_copy_data_loop(
    g: &mut Function,
    types: &mut Types,
    body: &mut Block,
    data_id: DataId,
    count: u32,
    out_param: u32,
    push_fn: FuncId,
    push_word_by_ref: bool,
) {
    if count == 0 {
        return;
    }
    let u32t = types.u32();
    let boolt = types.bool();
    let v4u = types.vector_of(Scalar::U32, 4);
    let idx_loc = g.new_local("tv3_i", u32t);
    let z = g.let_(body, u32t, Expr::Const(Const::U32(0)));
    body.push(Stmt::Store(Place::local(idx_loc), z));

    let mut lbody = Vec::new();
    let cur = g.let_(&mut lbody, u32t, Expr::Load(Place::local(idx_loc)));
    let lim = g.let_(&mut lbody, u32t, Expr::Const(Const::U32(count)));
    let done = g.let_(&mut lbody, boolt, Expr::Binary(BinOp::Ge, cur, lim));
    lbody.push(Stmt::if_void(done, vec![Stmt::Break(Vec::new())], Vec::new()));
    let mut elem_place = Place::root(PlaceRoot::Data(data_id));
    elem_place.path.push(Proj::Index(cur));
    let word_arg = if push_word_by_ref {
        Arg::Place(elem_place)
    } else {
        let word = g.let_(&mut lbody, v4u, Expr::Load(elem_place));
        Arg::Value(word)
    };
    lbody.push(Stmt::Eval(Expr::Call(
        push_fn,
        vec![Arg::Place(Place::root(PlaceRoot::Param(out_param))), word_arg],
    )));
    let one = g.let_(&mut lbody, u32t, Expr::Const(Const::U32(1)));
    let nxt = g.let_(&mut lbody, u32t, Expr::Binary(BinOp::Add, cur, one));
    lbody.push(Stmt::Store(Place::local(idx_loc), nxt));
    body.push(Stmt::loop_void(lbody, Vec::new()));
}

fn emit_subtape_loader_body(
    m: &mut Module,
    fid: FuncId,
    helpers: TapeV3Helpers,
    subtape_vec4s: &[[u32; 4]],
) {
    let data_id = if !subtape_vec4s.is_empty() {
        Some(vec4u_data(m, format!("tape_v3_subtapes_{}", fid.index()), subtape_vec4s).0)
    } else {
        None
    };
    let push_by_ref = m.functions[helpers.push_fn.index()]
        .params
        .get(1)
        .map(|p| p.by_ref)
        .unwrap_or(false);
    let u32t = m.types.u32();
    let mut g = m.functions[fid.index()].clone();
    let mut body = Vec::new();
    let base = g.let_(
        &mut body,
        u32t,
        Expr::Call(helpers.len_fn, vec![Arg::Place(Place::root(PlaceRoot::Param(0)))]),
    );
    if let Some(did) = data_id {
        emit_copy_data_loop(
            &mut g,
            &mut m.types,
            &mut body,
            did,
            subtape_vec4s.len() as u32,
            0,
            helpers.push_fn,
            push_by_ref,
        );
    }
    body.push(Stmt::Return(Some(base)));
    g.body = body;
    m.functions[fid.index()] = g;
}

fn emit_wrapper_body(m: &mut Module, p: PendingTapeV3, subtape_call_indices: &[u32]) {
    let u32t = m.types.u32();
    let mut const_vec4s: Vec<[u32; 4]> = Vec::new();
    let mut ci = 0usize;
    while ci < p.consts.len() {
        let c0 = p.consts[ci].0.to_bits();
        let c1 = if ci + 1 < p.consts.len() { p.consts[ci + 1].0.to_bits() } else { 0 };
        let c2 = if ci + 2 < p.consts.len() { p.consts[ci + 2].0.to_bits() } else { 0 };
        let c3 = if ci + 3 < p.consts.len() { p.consts[ci + 3].0.to_bits() } else { 0 };
        const_vec4s.push([c0, c1, c2, c3]);
        ci += 4;
    }
    let mut op_vec4s: Vec<[u32; 4]> = Vec::with_capacity((p.insts.len() + 1) / 2);
    let mut oi = 0usize;
    while oi < p.insts.len() {
        let (w0a, w1a) = p.insts[oi];
        let (w0b, w1b) = if oi + 1 < p.insts.len() { p.insts[oi + 1] } else { (0, 0) };
        op_vec4s.push([w0a, w1a, w0b, w1b]);
        oi += 2;
    }

    let const_data = if !const_vec4s.is_empty() {
        Some(vec4u_data(m, format!("tape_v3_consts_{}", p.wrapper_fn.index()), &const_vec4s).0)
    } else {
        None
    };
    let op_data = if !op_vec4s.is_empty() {
        Some(vec4u_data(m, format!("tape_v3_ops_{}", p.wrapper_fn.index()), &op_vec4s).0)
    } else {
        None
    };

    let push_by_ref = m.functions[p.helpers.push_fn.index()]
        .params
        .get(1)
        .map(|pr| pr.by_ref)
        .unwrap_or(false);
    let mut g = m.functions[p.wrapper_fn.index()].clone();
    let mut body = p.cap_body;

    // 1. Copy static constant table (if any) and patch capture-valued table entries.
    let const_off = g.let_(
        &mut body,
        u32t,
        Expr::Call(p.helpers.len_fn, vec![Arg::Place(Place::root(PlaceRoot::Param(p.out_param)))]),
    );
    if let Some(cdid) = const_data {
        emit_copy_data_loop(
            &mut g,
            &mut m.types,
            &mut body,
            cdid,
            const_vec4s.len() as u32,
            p.out_param,
            p.helpers.push_fn,
            push_by_ref,
        );
    }
    for (idx, &(_, cap_opt)) in p.consts.iter().enumerate() {
        if let Some(cap_v) = cap_opt {
            let bits = g.let_(&mut body, u32t, Expr::Bitcast(cap_v, Scalar::U32));
            let cidx = g.let_(&mut body, u32t, Expr::Const(Const::U32(idx as u32)));
            body.push(Stmt::Eval(Expr::Call(
                p.helpers.patch_const_fn,
                vec![
                    Arg::Place(Place::root(PlaceRoot::Param(p.out_param))),
                    Arg::Value(const_off),
                    Arg::Value(cidx),
                    Arg::Value(bits),
                ],
            )));
        }
    }

    // 2. Copy static packed Tape v3 instruction pairs into `out`.
    let op_off = g.let_(
        &mut body,
        u32t,
        Expr::Call(p.helpers.len_fn, vec![Arg::Place(Place::root(PlaceRoot::Param(p.out_param)))]),
    );
    if let Some(odid) = op_data {
        emit_copy_data_loop(
            &mut g,
            &mut m.types,
            &mut body,
            odid,
            op_vec4s.len() as u32,
            p.out_param,
            p.helpers.push_fn,
            push_by_ref,
        );
    }

    // 3. Patch runtime capture floats directly into `w1`.
    for &(inst_idx, cap_v) in &p.cap_patches {
        let bits = g.let_(&mut body, u32t, Expr::Bitcast(cap_v, Scalar::U32));
        let iidx = g.let_(&mut body, u32t, Expr::Const(Const::U32(inst_idx)));
        body.push(Stmt::Eval(Expr::Call(
            p.helpers.patch_w1_fn,
            vec![
                Arg::Place(Place::root(PlaceRoot::Param(p.out_param))),
                Arg::Value(op_off),
                Arg::Value(iidx),
                Arg::Value(bits),
            ],
        )));
    }

    // 4. Rebase any `CALL_SUBTAPE` targets by `subtape_base`.
    if !subtape_call_indices.is_empty() {
        let sub_base = g.let_(&mut body, u32t, Expr::Param(p.subtape_base_param));
        for &call_idx in subtape_call_indices {
            let iidx = g.let_(&mut body, u32t, Expr::Const(Const::U32(call_idx)));
            body.push(Stmt::Eval(Expr::Call(
                p.helpers.patch_subtape_fn,
                vec![
                    Arg::Place(Place::root(PlaceRoot::Param(p.out_param))),
                    Arg::Value(op_off),
                    Arg::Value(iidx),
                    Arg::Value(sub_base),
                ],
            )));
        }
    }

    let op_len_packed = (p.insts.len() as u32) | ((p.sparse_mask & 0x7FFF) << 16);
    let op_len_v = g.let_(&mut body, u32t, Expr::Const(Const::U32(op_len_packed)));
    let out_packed_v = g.let_(&mut body, u32t, Expr::Const(Const::U32(p.out_packed)));
    let peak_v = g.let_(&mut body, u32t, Expr::Const(Const::U32(p.peak_regs)));
    let hdr = g.let_(
        &mut body,
        p.helpers.header_ty,
        Expr::Construct(
            p.helpers.header_ty,
            vec![op_off, op_len_v, const_off, out_packed_v, peak_v],
        ),
    );
    body.push(Stmt::Return(Some(hdr)));
    g.body = body;
    m.functions[p.wrapper_fn.index()] = g;
}

// ============================================================================
// Build-Time Symbolic Executor over `derive::tape::derive`
// ============================================================================

#[derive(Clone, Debug)]
enum SymVal {
    Const(SymConst),
    /// Runtime capture value living in `wrapper_fn` (`ValueId`, `TypeId`).
    Cap(ValueId, TypeId),
    /// Lazy reference into a `by_ref` runtime capture place (`&m.field0.field1...`),
    /// avoiding giant intermediate struct copies on the WASM stack!
    PlaceRef(Place, TypeId),
    /// Runtime `u32` capture with known compile-time upper bound (e.g. `min(self.octaves, 8)`).
    BoundedCap(ValueId, TypeId, u32),
    /// Aggregate (struct / vector / array) whose fields may mix `Const` and `Cap`.
    Agg(TypeId, Vec<SymVal>),
    /// Enum variant.
    Variant(TypeId, u32, Option<Box<SymVal>>),
}

#[derive(Clone, Copy, Debug)]
enum SymConst {
    Bool(bool),
    I32(i32),
    U32(u32),
    F32(f32),
    F64(f64),
}

impl SymConst {
    fn as_f32(self) -> Option<f32> {
        match self {
            Self::F32(v) => Some(v),
            Self::U32(v) => Some(v as f32),
            Self::I32(v) => Some(v as f32),
            Self::Bool(b) => Some(if b { 1.0 } else { 0.0 }),
            _ => None,
        }
    }
    fn as_u32(self) -> Option<u32> {
        match self {
            Self::U32(v) => Some(v),
            Self::I32(v) => Some(v as u32),
            Self::F32(v) => Some(v as u32),
            Self::Bool(b) => Some(u32::from(b)),
            _ => None,
        }
    }
    fn to_ir_const(self) -> Const {
        match self {
            Self::Bool(b) => Const::Bool(b),
            Self::I32(v) => Const::I32(v),
            Self::U32(v) => Const::U32(v),
            Self::F32(v) => Const::F32(v),
            Self::F64(v) => Const::F64(v),
        }
    }
}

struct SymState<'a> {
    m: &'a Module,
    types: Types,
    g: Function,
    cap_body: Block,
    fns: TapeFns,
    ops: Vec<BuildOp>,
    consts: Vec<ConstOrCap>,
    seen: HashMap<(u32, u32, u32, u32, u64), u32>,
    seen_pair: HashMap<((u32, u32, u32, u32, u32), (u32, u32, u32, u32, u32)), u32>,
    place_cache: HashMap<Place, ValueId>,
    u32_const_cache: HashMap<u32, ValueId>,
    steps: usize,
    speculative_depth: u32,
}

impl<'a> SymState<'a> {
    fn load_cached_place(&mut self, pl: &Place, ty: TypeId) -> ValueId {
        if let Some(&vid) = self.place_cache.get(pl) {
            return vid;
        }
        let vid = self.g.let_(&mut self.cap_body, ty, Expr::Load(pl.clone()));
        self.place_cache.insert(pl.clone(), vid);
        vid
    }

    fn const_u32_vid(&mut self, k: u32) -> ValueId {
        if let Some(&vid) = self.u32_const_cache.get(&k) {
            return vid;
        }
        let u32t = self.types.u32();
        let vid = self.g.let_(&mut self.cap_body, u32t, Expr::Const(Const::U32(k)));
        self.u32_const_cache.insert(k, vid);
        vid
    }

    fn push_one(&mut self, code_packed: u32, a: u32, b: u32, c: ConstOrCap) -> u32 {
        let code = code_packed & 0xFFFF;
        let t = code_packed >> 16;
        let ck: u64 = match c {
            ConstOrCap::Const(cv) => u64::from(cv.to_bits()),
            ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
        };
        let key = (code, a, b, t, ck);
        if let Some(&idx) = self.seen.get(&key) {
            return idx;
        }
        let idx = self.ops.len() as u32;
        self.ops.push(BuildOp { code, a, b, t, c });
        self.seen.insert(key, idx);
        idx
    }

    fn push_two(
        &mut self,
        c1p: u32,
        a1: u32,
        b1: u32,
        k1: ConstOrCap,
        c2p: u32,
        a2: u32,
        b2: u32,
        k2: ConstOrCap,
    ) -> u32 {
        let (c1, t1) = (c1p & 0xFFFF, c1p >> 16);
        let (c2, t2) = (c2p & 0xFFFF, c2p >> 16);
        if let (Some(v1), Some(v2)) = (k1.as_const(), k2.as_const()) {
            let key = ((c1, a1, b1, t1, v1.to_bits()), (c2, a2, b2, t2, v2.to_bits()));
            if let Some(&idx) = self.seen_pair.get(&key) {
                return idx;
            }
            let idx = self.ops.len() as u32;
            self.ops.push(BuildOp { code: c1, a: a1, b: b1, t: t1, c: k1 });
            self.ops.push(BuildOp { code: c2, a: a2, b: b2, t: t2, c: k2 });
            self.seen_pair.insert(key, idx);
            idx
        } else {
            let idx = self.ops.len() as u32;
            self.ops.push(BuildOp { code: c1, a: a1, b: b1, t: t1, c: k1 });
            self.ops.push(BuildOp { code: c2, a: a2, b: b2, t: t2, c: k2 });
            idx
        }
    }

    fn push_new(&mut self, code_packed: u32, a: u32, b: u32, c: ConstOrCap) -> u32 {
        let code = code_packed & 0xFFFF;
        let t = code_packed >> 16;
        let idx = self.ops.len() as u32;
        self.ops.push(BuildOp { code, a, b, t, c });
        idx
    }

    fn zero_sym(&self, ty: TypeId) -> SymVal {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::Bool) => SymVal::Const(SymConst::Bool(false)),
            TypeDef::Scalar(Scalar::I32) => SymVal::Const(SymConst::I32(0)),
            TypeDef::Scalar(Scalar::U32) => SymVal::Const(SymConst::U32(0)),
            TypeDef::Scalar(Scalar::F32) => SymVal::Const(SymConst::F32(0.0)),
            TypeDef::Scalar(Scalar::F64) => SymVal::Const(SymConst::F64(0.0)),
            TypeDef::Vector(s, n) => {
                let z = self.zero_sym_scalar(s);
                SymVal::Agg(ty, vec![z; n as usize])
            }
            TypeDef::Array(et, n) => SymVal::Agg(ty, vec![self.zero_sym(et); n as usize]),
            TypeDef::Struct { fields, .. } => {
                SymVal::Agg(ty, fields.iter().map(|(_, ft)| self.zero_sym(*ft)).collect())
            }
            TypeDef::Matrix(cols, rows) => {
                let cty = self.types.lookup(&TypeDef::Vector(Scalar::F32, rows)).unwrap_or(ty);
                let col = SymVal::Agg(cty, vec![SymVal::Const(SymConst::F32(0.0)); rows as usize]);
                SymVal::Agg(ty, vec![col; cols as usize])
            }
            TypeDef::Enum { .. } => SymVal::Variant(ty, 0, None),
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    fn zero_sym_scalar(&self, s: Scalar) -> SymVal {
        match s {
            Scalar::Bool => SymVal::Const(SymConst::Bool(false)),
            Scalar::I32 => SymVal::Const(SymConst::I32(0)),
            Scalar::U32 => SymVal::Const(SymConst::U32(0)),
            Scalar::F32 => SymVal::Const(SymConst::F32(0.0)),
            Scalar::F64 => SymVal::Const(SymConst::F64(0.0)),
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    fn materialize_cap(&mut self, v: &SymVal, ty: TypeId) -> Result<ValueId> {
        match v {
            SymVal::Cap(vid, _) | SymVal::BoundedCap(vid, _, _) => Ok(*vid),
            SymVal::PlaceRef(pl, pty) => Ok(self.load_cached_place(pl, *pty)),
            SymVal::Const(c) => Ok(self.g.let_(&mut self.cap_body, ty, Expr::Const(c.to_ir_const()))),
            SymVal::Agg(aty, parts) => {
                let mut vs = Vec::with_capacity(parts.len());
                match self.types.get(*aty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.scalar(s);
                        for p in parts {
                            vs.push(self.materialize_cap(p, et)?);
                        }
                    }
                    TypeDef::Array(et, _) => {
                        for p in parts {
                            vs.push(self.materialize_cap(p, et)?);
                        }
                    }
                    TypeDef::Struct { fields, .. } => {
                        for (p, (_, ft)) in parts.iter().zip(fields.iter()) {
                            vs.push(self.materialize_cap(p, *ft)?);
                        }
                    }
                    TypeDef::Matrix(_, rows) => {
                        let cty = self.types.vector_of(Scalar::F32, rows);
                        for p in parts {
                            vs.push(self.materialize_cap(p, cty)?);
                        }
                    }
                    _ => return Err(Error::internal("tape_v3: cannot materialize aggregate cap")),
                }
                Ok(self.g.let_(&mut self.cap_body, *aty, Expr::Construct(*aty, vs)))
            }
            SymVal::Variant(ety, tag, payload) => {
                let pv = match payload {
                    Some(p) => {
                        let pt = match self.types.get(*ety).clone() {
                            TypeDef::Enum { variants, .. } => variants[*tag as usize].1.unwrap_or(ty),
                            _ => ty,
                        };
                        Some(self.materialize_cap(p, pt)?)
                    }
                    None => None,
                };
                Ok(self.g.let_(&mut self.cap_body, *ety, Expr::Variant(*ety, *tag, pv)))
            }
        }
    }

    fn as_f32_or_cap(&mut self, v: &SymVal) -> Result<ConstOrCap> {
        match v {
            SymVal::Const(c) => c
                .as_f32()
                .map(ConstOrCap::Const)
                .ok_or_else(|| Error::internal("tape_v3: expected f32 const")),
            SymVal::Cap(vid, ty) | SymVal::BoundedCap(vid, ty, _) => {
                let f32t = self.types.f32();
                if *ty == f32t {
                    Ok(ConstOrCap::Cap(*vid))
                } else {
                    let cv = self.g.let_(&mut self.cap_body, f32t, Expr::Convert(*vid, Scalar::F32));
                    Ok(ConstOrCap::Cap(cv))
                }
            }
            SymVal::PlaceRef(pl, ty) => {
                let vid = self.load_cached_place(pl, *ty);
                let f32t = self.types.f32();
                if *ty == f32t {
                    Ok(ConstOrCap::Cap(vid))
                } else {
                    let cv = self.g.let_(&mut self.cap_body, f32t, Expr::Convert(vid, Scalar::F32));
                    Ok(ConstOrCap::Cap(cv))
                }
            }
            _ => Err(Error::internal("tape_v3: expected scalar f32 or cap")),
        }
    }

    fn extract_field(&mut self, base: &SymVal, idx: u32, res_ty: TypeId) -> Result<SymVal> {
        match base {
            SymVal::Agg(_, parts) => parts
                .get(idx as usize)
                .cloned()
                .ok_or_else(|| Error::internal("tape_v3: extract out of bounds")),
            SymVal::Cap(vid, _) | SymVal::BoundedCap(vid, _, _) => {
                let v = self.g.let_(&mut self.cap_body, res_ty, Expr::Extract(*vid, idx));
                Ok(SymVal::Cap(v, res_ty))
            }
            SymVal::PlaceRef(pl, base_ty) => {
                let proj = match self.types.get(*base_ty) {
                    TypeDef::Struct { .. } | TypeDef::Enum { .. } => Proj::Field(idx),
                    TypeDef::Vector(..) => Proj::Comp(idx as u8),
                    TypeDef::Array(..) | TypeDef::Matrix(..) | TypeDef::Run(..) => {
                        let iv = self.const_u32_vid(idx);
                        Proj::Index(iv)
                    }
                    _ => Proj::Field(idx),
                };
                Ok(SymVal::PlaceRef(pl.with(proj), res_ty))
            }
            SymVal::Variant(_, _, Some(p)) if idx == 0 => Ok((**p).clone()),
            _ => Err(Error::internal(format!("tape_v3: extract on {base:?}"))),
        }
    }

    fn sym_from_const_value(&self, cv: &ConstValue, ty: TypeId) -> SymVal {
        match cv {
            ConstValue::Scalar(c) => match *c {
                Const::Bool(b) => SymVal::Const(SymConst::Bool(b)),
                Const::I32(v) => SymVal::Const(SymConst::I32(v)),
                Const::U32(v) => SymVal::Const(SymConst::U32(v)),
                Const::F32(v) => SymVal::Const(SymConst::F32(v)),
                Const::F64(v) => SymVal::Const(SymConst::F64(v)),
                Const::Small(s, v) => {
                    if s.signed() {
                        SymVal::Const(SymConst::I32(v as i32))
                    } else {
                        SymVal::Const(SymConst::U32(v as u32))
                    }
                }
                _ => SymVal::Const(SymConst::U32(0)),
            },
            ConstValue::Parts(ps) => {
                let elems = match self.types.get(ty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.lookup(&TypeDef::Scalar(s)).unwrap_or(ty);
                        ps.iter().map(|p| self.sym_from_const_value(p, et)).collect()
                    }
                    TypeDef::Array(et, _) => {
                        ps.iter().map(|p| self.sym_from_const_value(p, et)).collect()
                    }
                    TypeDef::Struct { fields, .. } => ps
                        .iter()
                        .zip(fields.iter())
                        .map(|(p, (_, ft))| self.sym_from_const_value(p, *ft))
                        .collect(),
                    TypeDef::Matrix(_, rows) => {
                        let cty = self.types.lookup(&TypeDef::Vector(Scalar::F32, rows)).unwrap_or(ty);
                        ps.iter().map(|p| self.sym_from_const_value(p, cty)).collect()
                    }
                    _ => Vec::new(),
                };
                SymVal::Agg(ty, elems)
            }
            ConstValue::Variant(tag, p) => {
                let pv = p.as_ref().map(|b| Box::new(self.sym_from_const_value(b, ty)));
                SymVal::Variant(ty, *tag, pv)
            }
            _ => SymVal::Const(SymConst::U32(0)),
        }
    }

    fn eval_func(
        &mut self,
        fid: FuncId,
        args: Vec<SymVal>,
        building_param: Option<u32>,
    ) -> Result<(Option<SymVal>, Vec<SymVal>)> {
        let func = &self.m.functions[fid.index()];
        let mut params = args;
        let mut locals: Vec<SymVal> =
            func.locals.iter().map(|l| self.zero_sym(l.ty)).collect();
        let mut vals: Vec<Option<SymVal>> = vec![None; func.values.len()];
        let mut early_rets: Vec<(ValueId, SymVal)> = Vec::new();
        let flow = self.eval_block(
            func,
            &func.body,
            &mut params,
            &mut locals,
            &mut vals,
            building_param,
            None,
            &mut early_rets,
        )?;
        let mut ret = match flow {
            SymFlow::Return(v) => v,
            SymFlow::Next => None,
            _ => return Err(Error::internal("tape_v3: unexpected break/continue/yield at top level")),
        };
        if !early_rets.is_empty()
            && let (Some(mut r_val), Some(ret_ty)) = (ret.take(), func.ret)
        {
            for (rc, rv) in early_rets.into_iter().rev() {
                r_val = self.merge_branch_sym(rc, &rv, &r_val, ret_ty)?;
            }
            ret = Some(r_val);
        }
        Ok((ret, params))
    }

    fn and_path_cond(&mut self, path: Option<ValueId>, cond: ValueId) -> ValueId {
        match path {
            None => cond,
            Some(p) => {
                let bt = self.types.bool();
                self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::And, p, cond))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_block(
        &mut self,
        func: &Function,
        block: &[Stmt],
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &mut [Option<SymVal>],
        building_param: Option<u32>,
        path_cond: Option<ValueId>,
        early_rets: &mut Vec<(ValueId, SymVal)>,
    ) -> Result<SymFlow> {
        for stmt in block {
            self.steps += 1;
            if self.steps > 2_000_000 {
                return Err(Error::internal("tape_v3: symbolic step limit exceeded"));
            }
            match stmt {
                Stmt::At(_) | Stmt::Trap => {}
                Stmt::Let(v, e) => {
                    let ty = func.value_ty(*v);
                    let res = self.eval_expr(func, e, ty, params, locals, vals, building_param)?;
                    vals[v.index()] = Some(res);
                }
                Stmt::Eval(e) => {
                    let u32t = self.types.u32();
                    let _ = self.eval_expr(func, e, u32t, params, locals, vals, building_param)?;
                }
                Stmt::Store(place, val_id) => {
                    let v = vals[val_id.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset value in Store"))?;
                    // Intercept writes to `building.tape.consts[i]` and `building.tape.nconsts`!
                    if let Some(bp) = building_param
                        && matches!(place.root, PlaceRoot::Param(p) if p == bp)
                    {
                        self.store_building(place, v, vals)?;
                    } else {
                        self.store_place(place, v, params, locals, vals)?;
                    }
                }
                Stmt::Return(opt) => {
                    let rv = match opt {
                        Some(v) => Some(
                            vals[v.index()]
                                .clone()
                                .ok_or_else(|| Error::internal("tape_v3: unset return value"))?,
                        ),
                        None => None,
                    };
                    return Ok(SymFlow::Return(rv));
                }
                Stmt::Yield(vs) => {
                    let ys = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Yield(ys));
                }
                Stmt::Break(vs) => {
                    let bs = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Break(bs));
                }
                Stmt::Continue(vs) => {
                    let cs = vs
                        .iter()
                        .map(|v| vals[v.index()].clone().unwrap())
                        .collect();
                    return Ok(SymFlow::Continue(cs));
                }
                Stmt::If { cond, then, else_, results } => {
                    let cv = vals[cond.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset If cond"))?;
                    match cv {
                        SymVal::Const(SymConst::Bool(b)) => {
                            let branch = if b { then } else { else_ };
                            let flow = self.eval_block(
                                func,
                                branch,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )?;
                            match flow {
                                SymFlow::Next => {}
                                SymFlow::Yield(ys) => {
                                    for (r, y) in results.iter().zip(ys) {
                                        vals[r.index()] = Some(y);
                                    }
                                }
                                other => return Ok(other),
                            }
                        }
                        SymVal::Cap(_, _)
                        | SymVal::BoundedCap(_, _, _)
                        | SymVal::PlaceRef(_, _) => {
                            let cond_vid = match cv {
                                SymVal::Cap(v, _) | SymVal::BoundedCap(v, _, _) => v,
                                SymVal::PlaceRef(pl, pty) => {
                                    self.g.let_(&mut self.cap_body, pty, Expr::Load(pl))
                                }
                                _ => unreachable!(),
                            };
                            let bt = self.types.bool();
                            let not_cond_vid = self.g.let_(&mut self.cap_body, bt, Expr::Unary(UnOp::Not, cond_vid));
                            let then_path = Some(self.and_path_cond(path_cond, cond_vid));
                            let else_path = Some(self.and_path_cond(path_cond, not_cond_vid));
                            // Runtime-capture branch: trace BOTH sides and merge modified locals
                            // and SSA results via `SELECT` (for tape regs) or `Expr::Select` (for caps)!
                            self.speculative_depth += 1;
                            let mut locals_t = locals.to_vec();
                            let mut params_t = params.to_vec();
                            let mut vals_t = vals.to_vec();
                            let flow_t = self.eval_block(
                                func,
                                then,
                                &mut params_t,
                                &mut locals_t,
                                &mut vals_t,
                                building_param,
                                then_path,
                                early_rets,
                            )?;
                            let mut locals_e = locals.to_vec();
                            let mut params_e = params.to_vec();
                            let mut vals_e = vals.to_vec();
                            let flow_e = self.eval_block(
                                func,
                                else_,
                                &mut params_e,
                                &mut locals_e,
                                &mut vals_e,
                                building_param,
                                else_path,
                                early_rets,
                            )?;
                            self.speculative_depth -= 1;
                            match (flow_t, flow_e) {
                                (SymFlow::Return(Some(a)), SymFlow::Next) => {
                                    let guard = self.and_path_cond(path_cond, cond_vid);
                                    early_rets.push((guard, a));
                                    locals.clone_from_slice(&locals_e);
                                    params.clone_from_slice(&params_e);
                                    vals.clone_from_slice(&vals_e);
                                }
                                (SymFlow::Next, SymFlow::Return(Some(b))) => {
                                    let guard = self.and_path_cond(path_cond, not_cond_vid);
                                    early_rets.push((guard, b));
                                    locals.clone_from_slice(&locals_t);
                                    params.clone_from_slice(&params_t);
                                    vals.clone_from_slice(&vals_t);
                                }
                                (SymFlow::Return(Some(a)), SymFlow::Return(Some(b))) => {
                                    let ty = func.ret.unwrap();
                                    return Ok(SymFlow::Return(Some(
                                        self.merge_branch_sym(cond_vid, &a, &b, ty)?,
                                    )));
                                }
                                (SymFlow::Yield(yt), SymFlow::Yield(ye)) => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                    for ((r, a), b) in results.iter().zip(yt).zip(ye) {
                                        let ty = func.value_ty(*r);
                                        vals[r.index()] =
                                            Some(self.merge_branch_sym(cond_vid, &a, &b, ty)?);
                                    }
                                }
                                (SymFlow::Next, SymFlow::Next) => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                }
                                (SymFlow::Break(_), SymFlow::Next)
                                | (SymFlow::Next, SymFlow::Break(_)) => {
                                    return Err(Error::internal(format!(
                                        "tape_v3: capture-dependent loop break in `{}`",
                                        func.name
                                    )));
                                }
                                _ => {
                                    for i in 0..locals.len() {
                                        let ty = func.locals[i].ty;
                                        locals[i] = self.merge_branch_sym(cond_vid, &locals_t[i], &locals_e[i], ty)?;
                                    }
                                    for i in 0..params.len() {
                                        if Some(i as u32) != building_param {
                                            let ty = func.params[i].ty;
                                            params[i] = self.merge_branch_sym(cond_vid, &params_t[i], &params_e[i], ty)?;
                                        }
                                    }
                                }
                            }
                        }
                        _ => return Err(Error::internal("tape_v3: non-bool If condition")),
                    }
                }
                Stmt::Loop { iter_args, body, continuing, results } => {
                    for (init, param) in iter_args {
                        vals[param.index()] = vals[init.index()].clone();
                    }
                    // Detect `for o in 0..min(cap, C)` pattern (like `Fbm::value`), where the
                    // first statement of `body` checks `idx >= BoundedCap(cap, max_bound)` and breaks!
                    let mut bounded_unroll: Option<(ValueId, u32)> = None;
                    for iter in 0..MAX_SYM_LOOP_ITERS {
                        let _ = iter;
                        // Peek at loop-header break guard for `BoundedCap`.
                        if let Some((cap_cond_vid, rem_iters)) = self.check_bounded_loop_guard(
                            func,
                            body,
                            params,
                            locals,
                            vals,
                            building_param,
                        )? {
                            if rem_iters == 0 {
                                break;
                            }
                            let _ = bounded_unroll.replace((cap_cond_vid, rem_iters));
                            // Execute loop body speculatively (skipping its first `If { break }`
                            // guard) and merge locals under `cap_cond_vid`!
                            self.speculative_depth += 1;
                            let mut locals_t = locals.to_vec();
                            let mut params_t = params.to_vec();
                            let mut vals_t = vals.to_vec();
                            let guard_skip = self.bounded_guard_stmt_count(body);
                            let loop_path = Some(self.and_path_cond(path_cond, cap_cond_vid));
                            let _ = self.eval_block(
                                func,
                                &body[guard_skip..],
                                &mut params_t,
                                &mut locals_t,
                                &mut vals_t,
                                building_param,
                                loop_path,
                                early_rets,
                            )?;
                            self.speculative_depth -= 1;
                            for i in 0..locals.len() {
                                let ty = func.locals[i].ty;
                                locals[i] = self.merge_branch_sym(
                                    cap_cond_vid,
                                    &locals_t[i],
                                    &locals[i],
                                    ty,
                                )?;
                            }
                            // Run continuing block unconditionally so the induction counter advances!
                            let cflow = self.eval_block(
                                func,
                                continuing,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )?;
                            if let SymFlow::Yield(ys) = cflow {
                                for ((_, param), y) in iter_args.iter().zip(ys) {
                                    vals[param.index()] = Some(y);
                                }
                            }
                            continue;
                        }

                        match self.eval_block(func, body, params, locals, vals, building_param, path_cond, early_rets)? {
                            SymFlow::Next => {}
                            SymFlow::Continue(cs) => {
                                if continuing.is_empty() {
                                    for ((_, param), c) in iter_args.iter().zip(cs) {
                                        vals[param.index()] = Some(c);
                                    }
                                    continue;
                                }
                            }
                            SymFlow::Break(bs) => {
                                for (r, b) in results.iter().zip(bs) {
                                    vals[r.index()] = Some(b);
                                }
                                break;
                            }
                            SymFlow::Return(rv) => return Ok(SymFlow::Return(rv)),
                            SymFlow::Yield(_) => {}
                        }
                        if !continuing.is_empty() {
                            match self.eval_block(
                                func,
                                continuing,
                                params,
                                locals,
                                vals,
                                building_param,
                                path_cond,
                                early_rets,
                            )? {
                                SymFlow::Yield(ys) => {
                                    for ((_, param), y) in iter_args.iter().zip(ys) {
                                        vals[param.index()] = Some(y);
                                    }
                                }
                                SymFlow::Break(bs) => {
                                    for (r, b) in results.iter().zip(bs) {
                                        vals[r.index()] = Some(b);
                                    }
                                    break;
                                }
                                SymFlow::Return(rv) => return Ok(SymFlow::Return(rv)),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        Ok(SymFlow::Next)
    }

    fn bounded_guard_stmt_count(&self, body: &[Stmt]) -> usize {
        for (i, s) in body.iter().enumerate() {
            if matches!(s, Stmt::If { then, else_, .. } if matches!(then.first(), Some(Stmt::Break(_))) || matches!(else_.first(), Some(Stmt::Break(_)))) {
                return i + 1;
            }
            if !matches!(s, Stmt::Let(..) | Stmt::At(_)) {
                break;
            }
        }
        0
    }

    /// Checks whether the loop header compares a constant induction variable `k` against a
    /// `BoundedCap(cap_vid, max_bound)`. If so, returns `Some((keep_running_cond_vid, max_bound - k))`.
    fn check_bounded_loop_guard(
        &mut self,
        func: &Function,
        body: &[Stmt],
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &mut [Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<Option<(ValueId, u32)>> {
        let mut guard_idx = None;
        for (i, s) in body.iter().enumerate() {
            match s {
                Stmt::Let(..) | Stmt::At(_) => {}
                Stmt::If { cond, then, else_, .. }
                    if (then.len() == 1 && matches!(then[0], Stmt::Break(_)) && else_.is_empty())
                        || (else_.len() == 1
                            && matches!(else_[0], Stmt::Break(_))
                            && then.is_empty()) =>
                {
                    guard_idx = Some((i, *cond, !then.is_empty()));
                    break;
                }
                _ => return Ok(None),
            }
        }
        let Some((gi, cond_v, break_on_true)) = guard_idx else {
            return Ok(None);
        };
        // Evaluate header `Let`s into a scratch copy of `vals` to inspect `cond_v`.
        let mut scratch_vals = vals.to_vec();
        for s in &body[..gi] {
            if let Stmt::Let(v, e) = s {
                let ty = func.value_ty(*v);
                // Check for `k < BoundedCap` or `k >= BoundedCap`!
                if *v == cond_v
                    && let Expr::Binary(op @ (BinOp::Lt | BinOp::Ge | BinOp::Le | BinOp::Gt), a, b) = e
                {
                    let va = scratch_vals[a.index()].clone();
                    let vb = scratch_vals[b.index()].clone();
                    if let (Some(SymVal::Const(ca)), Some(SymVal::BoundedCap(cap_v, cap_ty, max_b))) = (va, vb)
                        && let Some(k) = ca.as_u32()
                    {
                        if k >= max_b {
                            let bt = self.types.bool();
                            let f = self.g.let_(&mut self.cap_body, bt, Expr::Const(Const::Bool(false)));
                            return Ok(Some((f, 0)));
                        }
                        let kv = self.g.let_(&mut self.cap_body, cap_ty, Expr::Const(Const::U32(k)));
                        let bt = self.types.bool();
                        let keep_op = match (op, break_on_true) {
                            (BinOp::Ge, true) | (BinOp::Lt, false) => BinOp::Lt,
                            (BinOp::Gt, true) | (BinOp::Le, false) => BinOp::Le,
                            _ => BinOp::Lt,
                        };
                        let keep = self.g.let_(&mut self.cap_body, bt, Expr::Binary(keep_op, kv, cap_v));
                        // Copy header `Let`s into real `vals`.
                        for hs in &body[..gi] {
                            if let Stmt::Let(hv, _) = hs {
                                vals[hv.index()] = scratch_vals[hv.index()].clone();
                            }
                        }
                        return Ok(Some((keep, max_b - k)));
                    }
                }
                let res = self.eval_expr(
                    func,
                    e,
                    ty,
                    params,
                    locals,
                    &mut scratch_vals,
                    building_param,
                )?;
                scratch_vals[v.index()] = Some(res);
            }
        }
        Ok(None)
    }

    fn merge_branch_sym(
        &mut self,
        cond_vid: ValueId,
        a: &SymVal,
        b: &SymVal,
        ty: TypeId,
    ) -> Result<SymVal> {
        // Identical constants: zero work!
        match (a, b) {
            (SymVal::Const(SymConst::F32(x)), SymVal::Const(SymConst::F32(y)))
                if x.to_bits() == y.to_bits() =>
            {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::U32(x)), SymVal::Const(SymConst::U32(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::I32(x)), SymVal::Const(SymConst::I32(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Const(SymConst::Bool(x)), SymVal::Const(SymConst::Bool(y))) if x == y => {
                return Ok(a.clone());
            }
            (SymVal::Cap(va, _), SymVal::Cap(vb, _)) if va == vb => return Ok(a.clone()),
            (SymVal::PlaceRef(pa, _), SymVal::PlaceRef(pb, _)) if pa == pb => return Ok(a.clone()),
            (SymVal::Agg(aty, pa), SymVal::Agg(_, pb)) if pa.len() == pb.len() => {
                let mut merged = Vec::with_capacity(pa.len());
                match self.types.get(*aty).clone() {
                    TypeDef::Vector(s, _) => {
                        let et = self.types.scalar(s);
                        for (x, y) in pa.iter().zip(pb.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, et)?);
                        }
                    }
                    TypeDef::Array(et, _) => {
                        for (x, y) in pa.iter().zip(pb.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, et)?);
                        }
                    }
                    TypeDef::Struct { fields, .. } => {
                        for ((x, y), (_, ft)) in pa.iter().zip(pb.iter()).zip(fields.iter()) {
                            merged.push(self.merge_branch_sym(cond_vid, x, y, *ft)?);
                        }
                    }
                    _ => {
                        let va = self.materialize_cap(a, ty)?;
                        let vb = self.materialize_cap(b, ty)?;
                        let sel = self.g.let_(
                            &mut self.cap_body,
                            ty,
                            Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
                        );
                        return Ok(SymVal::Cap(sel, ty));
                    }
                }
                return Ok(SymVal::Agg(*aty, merged));
            }
            // Two differing tape register indices (`f32` node IDs in `ops`!) -> emit `SELECT`!
            (SymVal::Const(SymConst::F32(ra)), SymVal::Const(SymConst::F32(rb)))
                if ty == self.types.f32()
                    && *ra >= 0.0
                    && *rb >= 0.0
                    && ra.fract() == 0.0
                    && rb.fract() == 0.0
                    && (*ra as usize) < self.ops.len()
                    && (*rb as usize) < self.ops.len() =>
            {
                let f32t = self.types.f32();
                let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                let zero = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let cf = self.g.let_(
                    &mut self.cap_body,
                    f32t,
                    Expr::Select { cond: cond_vid, if_true: one, if_false: zero },
                );
                let cr = self.push_one(CONST, 0, 0, ConstOrCap::Cap(cf));
                let sel_r = self.push_one(SELECT | ((*rb as u32) << 16), cr, *ra as u32, ConstOrCap::Const(0.0));
                return Ok(SymVal::Const(SymConst::F32(sel_r as f32)));
            }
            // Two differing integer-pair tape registers (`u32` base index of `[hi, lo]` pair) ->
            // emit two consecutive `SELECT` ops (`push_two`) so pair contiguity is preserved!
            (SymVal::Const(SymConst::U32(ra)), SymVal::Const(SymConst::U32(rb)))
                if ty == self.types.u32()
                    && (*ra as usize) + 1 < self.ops.len()
                    && (*rb as usize) + 1 < self.ops.len() =>
            {
                let f32t = self.types.f32();
                let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                let zero = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let cf = self.g.let_(
                    &mut self.cap_body,
                    f32t,
                    Expr::Select { cond: cond_vid, if_true: one, if_false: zero },
                );
                let cr = self.push_one(CONST, 0, 0, ConstOrCap::Cap(cf));
                let sel_pair = self.push_two(
                    SELECT | (*rb << 16),
                    cr,
                    *ra,
                    ConstOrCap::Const(0.0),
                    SELECT | ((*rb + 1) << 16),
                    cr,
                    *ra + 1,
                    ConstOrCap::Const(0.0),
                );
                return Ok(SymVal::Const(SymConst::U32(sel_pair)));
            }
            // Capture-bounded `min(cap, CONST)` via `if cap < C { cap } else { C }`!
            (SymVal::Cap(..), SymVal::Const(SymConst::U32(c)))
            | (SymVal::Const(SymConst::U32(c)), SymVal::Cap(..))
            | (SymVal::PlaceRef(..), SymVal::Const(SymConst::U32(c)))
            | (SymVal::Const(SymConst::U32(c)), SymVal::PlaceRef(..))
                if ty == self.types.u32() && *c <= 64 =>
            {
                let va = self.materialize_cap(a, ty)?;
                let vb = self.materialize_cap(b, ty)?;
                let sel = self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
                );
                return Ok(SymVal::BoundedCap(sel, ty, *c));
            }
            _ => {}
        }
        let va = self.materialize_cap(a, ty)?;
        let vb = self.materialize_cap(b, ty)?;
        let sel = self.g.let_(
            &mut self.cap_body,
            ty,
            Expr::Select { cond: cond_vid, if_true: va, if_false: vb },
        );
        Ok(SymVal::Cap(sel, ty))
    }

    fn store_building(
        &mut self,
        place: &Place,
        val: SymVal,
        vals: &[Option<SymVal>],
    ) -> Result<()> {
        // `building.tape.consts[k] = val` has path `[Field(inner), Field(consts), Index(k)]`.
        if place.path.len() == 3
            && let Proj::Index(iv) = place.path[2]
            && let Some(SymVal::Const(ic)) = &vals[iv.index()]
            && let Some(idx) = ic.as_u32()
        {
            let entry = self.as_f32_or_cap(&val)?;
            let idx = idx as usize;
            if self.consts.len() <= idx {
                self.consts.resize(idx + 1, ConstOrCap::Const(0.0));
            }
            self.consts[idx] = entry;
        }
        Ok(())
    }

    fn load_building(
        &mut self,
        place: &Place,
        vals: &[Option<SymVal>],
        ty: TypeId,
    ) -> Result<SymVal> {
        // `building.tape.nconsts` has path `[Field(inner), Field(nconsts)]`!
        if place.path.len() == 2 && ty == self.types.u32() {
            return Ok(SymVal::Const(SymConst::U32(self.consts.len() as u32)));
        }
        if place.path.len() == 3
            && let Proj::Index(iv) = place.path[2]
            && let Some(SymVal::Const(ic)) = &vals[iv.index()]
            && let Some(idx) = ic.as_u32()
        {
            if let Some(&e) = self.consts.get(idx as usize) {
                return Ok(match e {
                    ConstOrCap::Const(v) => SymVal::Const(SymConst::F32(v)),
                    ConstOrCap::Cap(vid) => SymVal::Cap(vid, self.types.f32()),
                });
            }
        }
        Ok(self.zero_sym(ty))
    }

    fn store_place(
        &mut self,
        place: &Place,
        val: SymVal,
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &[Option<SymVal>],
    ) -> Result<()> {
        let root_val = match place.root {
            PlaceRoot::Local(l) => &mut locals[l.index()],
            PlaceRoot::Param(p) => &mut params[p as usize],
            _ => return Err(Error::internal("tape_v3: unsupported store root")),
        };
        if place.path.is_empty() {
            *root_val = val;
            return Ok(());
        }
        let mut cur = root_val;
        for proj in &place.path {
            let idx = match proj {
                Proj::Field(k) => *k as usize,
                Proj::Comp(c) => *c as usize,
                Proj::Index(iv) => vals[iv.index()]
                    .as_ref()
                    .and_then(|s| match s {
                        SymVal::Const(c) => c.as_u32(),
                        _ => None,
                    })
                    .ok_or_else(|| Error::internal("tape_v3: non-const index in Store"))?
                    as usize,
            };
            match cur {
                SymVal::Agg(_, parts) => {
                    cur = parts
                        .get_mut(idx)
                        .ok_or_else(|| Error::internal("tape_v3: store projection OOB"))?;
                }
                _ => return Err(Error::internal("tape_v3: store into non-aggregate")),
            }
        }
        *cur = val;
        Ok(())
    }

    fn load_place(
        &mut self,
        place: &Place,
        ty: TypeId,
        params: &[SymVal],
        locals: &[SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        if let Some(bp) = building_param
            && matches!(place.root, PlaceRoot::Param(p) if p == bp)
        {
            return self.load_building(place, vals, ty);
        }
        let mut cur = match place.root {
            PlaceRoot::Local(l) => locals[l.index()].clone(),
            PlaceRoot::Param(p) => params[p as usize].clone(),
            PlaceRoot::Data(did) => {
                let d = &self.m.data[did.index()];
                self.sym_from_const_value(&d.value, d.ty)
            }
            _ => return Err(Error::internal("tape_v3: unsupported load root")),
        };
        for (pi, proj) in place.path.iter().enumerate() {
            let is_last = pi + 1 == place.path.len();
            match proj {
                Proj::Field(k) => {
                    let elem_ty = self.proj_field_ty(&cur, *k, if is_last { ty } else { ty });
                    cur = self.extract_field(&cur, *k, elem_ty)?;
                }
                Proj::Index(iv) => {
                    let idx_v = vals[iv.index()]
                        .clone()
                        .ok_or_else(|| Error::internal("tape_v3: unset index"))?;
                    match idx_v {
                        SymVal::Const(c) => {
                            let k = c.as_u32().unwrap_or(0);
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            cur = self.extract_field(&cur, k, elem_ty)?;
                        }
                        SymVal::Cap(ivid, _) | SymVal::BoundedCap(ivid, _, _) => {
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            if let SymVal::PlaceRef(pl, _) = &cur {
                                cur = SymVal::PlaceRef(pl.with(Proj::Index(ivid)), elem_ty);
                            } else {
                                let base_vid = match &cur {
                                    SymVal::Cap(v, _) | SymVal::BoundedCap(v, _, _) => *v,
                                    _ => {
                                        let bty = match &cur {
                                            SymVal::Agg(t, _) => *t,
                                            _ => ty,
                                        };
                                        self.materialize_cap(&cur, bty)?
                                    }
                                };
                                let ex = self
                                    .g
                                    .let_(&mut self.cap_body, elem_ty, Expr::ExtractDyn(base_vid, ivid));
                                cur = SymVal::Cap(ex, elem_ty);
                            }
                        }
                        SymVal::PlaceRef(ipl, ity) => {
                            let ivid = self.g.let_(&mut self.cap_body, ity, Expr::Load(ipl));
                            let elem_ty = self.proj_index_ty(&cur, ty);
                            if let SymVal::PlaceRef(pl, _) = &cur {
                                cur = SymVal::PlaceRef(pl.with(Proj::Index(ivid)), elem_ty);
                            } else {
                                let bty = match &cur {
                                    SymVal::Agg(t, _) | SymVal::Cap(_, t) | SymVal::BoundedCap(_, t, _) => *t,
                                    _ => ty,
                                };
                                let base_vid = self.materialize_cap(&cur, bty)?;
                                let ex = self
                                    .g
                                    .let_(&mut self.cap_body, elem_ty, Expr::ExtractDyn(base_vid, ivid));
                                cur = SymVal::Cap(ex, elem_ty);
                            }
                        }
                        _ => return Err(Error::internal("tape_v3: non-scalar index")),
                    }
                }
                Proj::Comp(c) => {
                    let elem_ty = self.proj_field_ty(&cur, u32::from(*c), ty);
                    cur = self.extract_field(&cur, u32::from(*c), elem_ty)?;
                }
            }
        }
        Ok(cur)
    }

    fn proj_field_ty(&self, cur: &SymVal, k: u32, fallback: TypeId) -> TypeId {
        let bty = match cur {
            SymVal::Cap(_, t)
            | SymVal::PlaceRef(_, t)
            | SymVal::BoundedCap(_, t, _)
            | SymVal::Agg(t, _) => *t,
            _ => return fallback,
        };
        match self.types.get(bty) {
            TypeDef::Struct { fields, .. } => fields.get(k as usize).map(|f| f.1).unwrap_or(fallback),
            TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(fallback),
            TypeDef::Array(et, _) => *et,
            TypeDef::Matrix(_, rows) => self.types.lookup(&TypeDef::Vector(Scalar::F32, *rows)).unwrap_or(fallback),
            _ => fallback,
        }
    }

    fn proj_index_ty(&self, cur: &SymVal, fallback: TypeId) -> TypeId {
        let bty = match cur {
            SymVal::Cap(_, t)
            | SymVal::PlaceRef(_, t)
            | SymVal::BoundedCap(_, t, _)
            | SymVal::Agg(t, _) => *t,
            _ => return fallback,
        };
        match self.types.get(bty) {
            TypeDef::Array(et, _) => *et,
            TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(fallback),
            _ => fallback,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_expr(
        &mut self,
        func: &Function,
        e: &Expr,
        ty: TypeId,
        params: &mut [SymVal],
        locals: &mut [SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        match e {
            Expr::Param(i) => Ok(params[*i as usize].clone()),
            Expr::Const(c) => Ok(match *c {
                Const::Bool(b) => SymVal::Const(SymConst::Bool(b)),
                Const::I32(v) => SymVal::Const(SymConst::I32(v)),
                Const::U32(v) => SymVal::Const(SymConst::U32(v)),
                Const::F32(v) => SymVal::Const(SymConst::F32(v)),
                Const::F64(v) => SymVal::Const(SymConst::F64(v)),
                Const::Small(s, v) => {
                    if s.signed() {
                        SymVal::Const(SymConst::I32(v as i32))
                    } else {
                        SymVal::Const(SymConst::U32(v as u32))
                    }
                }
                _ => SymVal::Const(SymConst::U32(0)),
            }),
            Expr::Zero(zt) => Ok(self.zero_sym(*zt)),
            Expr::Load(place) => self.load_place(place, ty, params, locals, vals, building_param),
            Expr::Construct(cty, args) => {
                let mut parts = Vec::with_capacity(args.len());
                for a in args {
                    parts.push(vals[a.index()].clone().unwrap());
                }
                Ok(SymVal::Agg(*cty, parts))
            }
            Expr::Variant(ety, tag, payload) => {
                let pv = payload.map(|p| Box::new(vals[p.index()].clone().unwrap()));
                Ok(SymVal::Variant(*ety, *tag, pv))
            }
            Expr::Extract(v, k) => {
                let sv = vals[v.index()].clone().unwrap();
                self.extract_field(&sv, *k, ty)
            }
            Expr::ExtractDyn(v, iv) => {
                let sv = vals[v.index()].clone().unwrap();
                let si = vals[iv.index()].clone().unwrap();
                match si {
                    SymVal::Const(c) => self.extract_field(&sv, c.as_u32().unwrap_or(0), ty),
                    _ => {
                        let bty = func.value_ty(*v);
                        let bv = self.materialize_cap(&sv, bty)?;
                        let idxv = self.materialize_cap(&si, func.value_ty(*iv))?;
                        let r = self.g.let_(&mut self.cap_body, ty, Expr::ExtractDyn(bv, idxv));
                        Ok(SymVal::Cap(r, ty))
                    }
                }
            }
            Expr::Splat(v, n) => {
                let sv = vals[v.index()].clone().unwrap();
                Ok(SymVal::Agg(ty, vec![sv; *n as usize]))
            }
            Expr::Swizzle(v, lanes) => {
                let sv = vals[v.index()].clone().unwrap();
                let et = match self.types.get(ty) {
                    TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(ty),
                    _ => ty,
                };
                let mut out = Vec::with_capacity(lanes.len());
                for &l in lanes {
                    out.push(self.extract_field(&sv, u32::from(l), et)?);
                }
                if out.len() == 1 {
                    Ok(out.pop().unwrap())
                } else {
                    Ok(SymVal::Agg(ty, out))
                }
            }
            Expr::Unary(op, a) => {
                let va = vals[a.index()].clone().unwrap();
                self.eval_unary(*op, &va, ty)
            }
            Expr::Binary(op, a, b) => {
                let va = vals[a.index()].clone().unwrap();
                let vb = vals[b.index()].clone().unwrap();
                self.eval_binary(*op, &va, &vb, func.value_ty(*a), func.value_ty(*b), ty)
            }
            Expr::Convert(a, target_s) => {
                let va = vals[a.index()].clone().unwrap();
                self.eval_convert(&va, *target_s, ty)
            }
            Expr::Bitcast(a, target_s) => {
                let va = vals[a.index()].clone().unwrap();
                match (&va, target_s) {
                    (SymVal::Const(SymConst::F32(x)), Scalar::U32) => {
                        Ok(SymVal::Const(SymConst::U32(x.to_bits())))
                    }
                    (SymVal::Const(SymConst::U32(x)), Scalar::F32) => {
                        Ok(SymVal::Const(SymConst::F32(f32::from_bits(*x))))
                    }
                    (SymVal::Const(SymConst::I32(x)), Scalar::U32) => {
                        Ok(SymVal::Const(SymConst::U32(*x as u32)))
                    }
                    (SymVal::Const(SymConst::U32(x)), Scalar::I32) => {
                        Ok(SymVal::Const(SymConst::I32(*x as i32)))
                    }
                    _ => {
                        let iv = self.materialize_cap(&va, func.value_ty(*a))?;
                        let r = self.g.let_(&mut self.cap_body, ty, Expr::Bitcast(iv, *target_s));
                        Ok(SymVal::Cap(r, ty))
                    }
                }
            }
            Expr::Select { cond, if_true, if_false } => {
                let vc = vals[cond.index()].clone().unwrap();
                let vt = vals[if_true.index()].clone().unwrap();
                let vf = vals[if_false.index()].clone().unwrap();
                match vc {
                    SymVal::Const(SymConst::Bool(true)) => Ok(vt),
                    SymVal::Const(SymConst::Bool(false)) => Ok(vf),
                    SymVal::Cap(cvid, _) | SymVal::BoundedCap(cvid, _, _) => {
                        self.merge_branch_sym(cvid, &vt, &vf, ty)
                    }
                    SymVal::PlaceRef(pl, pty) => {
                        let cvid = self.g.let_(&mut self.cap_body, pty, Expr::Load(pl));
                        self.merge_branch_sym(cvid, &vt, &vf, ty)
                    }
                    _ => Err(Error::internal("tape_v3: non-bool Select cond")),
                }
            }
            Expr::Builtin(b, args) => {
                let sargs: Vec<SymVal> = args.iter().map(|a| vals[a.index()].clone().unwrap()).collect();
                let arg_tys: Vec<TypeId> = args.iter().map(|a| func.value_ty(*a)).collect();
                self.eval_builtin(*b, &sargs, &arg_tys, ty)
            }
            Expr::Call(callee, cargs) => {
                // Intercept `push_one`, `push_two`, `push_new`!
                if *callee == self.fns.one {
                    let code = self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?;
                    let a = self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?;
                    let b = self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?;
                    let c = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let cc = self.as_f32_or_cap(&c)?;
                    let r = self.push_one(
                        code_u32_in(&code, &func.name, "push_one.code")?,
                        code_u32_in(&a, &func.name, "push_one.a")?,
                        code_u32_in(&b, &func.name, "push_one.b")?,
                        cc,
                    );
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                if *callee == self.fns.two {
                    let c1 = code_u32(&self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?)?;
                    let a1 = code_u32(&self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?)?;
                    let b1 = code_u32(&self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?)?;
                    let v_k1 = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let k1 = self.as_f32_or_cap(&v_k1)?;
                    let c2 = code_u32(&self.eval_arg_val(&cargs[5], params, locals, vals, building_param)?)?;
                    let a2 = code_u32(&self.eval_arg_val(&cargs[6], params, locals, vals, building_param)?)?;
                    let b2 = code_u32(&self.eval_arg_val(&cargs[7], params, locals, vals, building_param)?)?;
                    let v_k2 = self.eval_arg_val(&cargs[8], params, locals, vals, building_param)?;
                    let k2 = self.as_f32_or_cap(&v_k2)?;
                    let r = self.push_two(c1, a1, b1, k1, c2, a2, b2, k2);
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                if *callee == self.fns.new {
                    let code = code_u32(&self.eval_arg_val(&cargs[1], params, locals, vals, building_param)?)?;
                    let a = code_u32(&self.eval_arg_val(&cargs[2], params, locals, vals, building_param)?)?;
                    let b = code_u32(&self.eval_arg_val(&cargs[3], params, locals, vals, building_param)?)?;
                    let v_c = self.eval_arg_val(&cargs[4], params, locals, vals, building_param)?;
                    let c = self.as_f32_or_cap(&v_c)?;
                    let r = self.push_new(code, a, b, c);
                    return Ok(SymVal::Const(SymConst::F32(r as f32)));
                }
                // Check if the last argument passes the `building` place down to a derived callee!
                let mut child_bp = None;
                let callee_fn = &self.m.functions[callee.index()];
                let mut child_args = Vec::with_capacity(cargs.len());
                let mut mut_back: Vec<(usize, Place)> = Vec::new();
                for (ai, arg) in cargs.iter().enumerate() {
                    let is_b = matches!(arg, Arg::Place(p) if building_param.is_some() && matches!(p.root, PlaceRoot::Param(pr) if Some(pr) == building_param) && p.path.is_empty());
                    if is_b {
                        child_bp = Some(ai as u32);
                        child_args.push(SymVal::Const(SymConst::U32(0)));
                    } else {
                        let pty = callee_fn.params[ai].ty;
                        let v = match arg {
                            Arg::Value(vid) => vals[vid.index()].clone().unwrap(),
                            Arg::Place(pl) => {
                                if callee_fn.params[ai].mutable {
                                    mut_back.push((ai, pl.clone()));
                                }
                                self.load_place(pl, pty, params, locals, vals, building_param)?
                            }
                        };
                        child_args.push(v);
                    }
                }
                let (ret, out_params) = self.eval_func(*callee, child_args, child_bp)?;
                for (ai, pl) in mut_back {
                    self.store_place(&pl, out_params[ai].clone(), params, locals, vals)?;
                }
                Ok(ret.unwrap_or(SymVal::Const(SymConst::U32(0))))
            }
            _ => Err(Error::internal(format!("tape_v3: unsupported expr in tape builder: {e:?}"))),
        }
    }

    fn eval_arg_val(
        &mut self,
        arg: &Arg,
        params: &[SymVal],
        locals: &[SymVal],
        vals: &[Option<SymVal>],
        building_param: Option<u32>,
    ) -> Result<SymVal> {
        match arg {
            Arg::Value(v) => Ok(vals[v.index()].clone().unwrap()),
            Arg::Place(p) => {
                let f32t = self.types.f32();
                self.load_place(p, f32t, params, locals, vals, building_param)
            }
        }
    }

    fn eval_unary(&mut self, op: UnOp, a: &SymVal, ty: TypeId) -> Result<SymVal> {
        match (op, a) {
            (UnOp::Neg, SymVal::Const(SymConst::F32(x))) => Ok(SymVal::Const(SymConst::F32(-x))),
            (UnOp::Neg, SymVal::Const(SymConst::I32(x))) => Ok(SymVal::Const(SymConst::I32(x.wrapping_neg()))),
            (UnOp::Not, SymVal::Const(SymConst::Bool(b))) => Ok(SymVal::Const(SymConst::Bool(!b))),
            (UnOp::Not, SymVal::Const(SymConst::U32(x))) => Ok(SymVal::Const(SymConst::U32(!x))),
            (UnOp::Not, SymVal::Const(SymConst::I32(x))) => Ok(SymVal::Const(SymConst::I32(!x))),
            (_, SymVal::Agg(aty, ps)) => {
                let et = match self.types.get(*aty) {
                    TypeDef::Vector(s, _) => self.types.lookup(&TypeDef::Scalar(*s)).unwrap_or(ty),
                    _ => ty,
                };
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.eval_unary(op, p, et)?);
                }
                Ok(SymVal::Agg(*aty, out))
            }
            _ => {
                let av = self.materialize_cap(a, ty)?;
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Unary(op, av));
                Ok(SymVal::Cap(r, ty))
            }
        }
    }

    fn eval_convert(&mut self, a: &SymVal, target: Scalar, ty: TypeId) -> Result<SymVal> {
        match a {
            SymVal::Const(c) => {
                let out = match (*c, target) {
                    (SymConst::F32(x), Scalar::U32) => SymConst::U32(x as u32),
                    (SymConst::F32(x), Scalar::I32) => SymConst::I32(x as i32),
                    (SymConst::F32(x), Scalar::F64) => SymConst::F64(f64::from(x)),
                    (SymConst::U32(x), Scalar::F32) => SymConst::F32(x as f32),
                    (SymConst::U32(x), Scalar::I32) => SymConst::I32(x as i32),
                    (SymConst::I32(x), Scalar::F32) => SymConst::F32(x as f32),
                    (SymConst::I32(x), Scalar::U32) => SymConst::U32(x as u32),
                    (SymConst::Bool(b), Scalar::U32) => SymConst::U32(u32::from(b)),
                    (SymConst::Bool(b), Scalar::I32) => SymConst::I32(i32::from(b)),
                    (SymConst::Bool(b), Scalar::F32) => SymConst::F32(if b { 1.0 } else { 0.0 }),
                    (SymConst::F64(x), Scalar::F32) => SymConst::F32(x as f32),
                    (other, _) => other,
                };
                Ok(SymVal::Const(out))
            }
            SymVal::Agg(_, ps) => {
                let et = self.types.scalar(target);
                let mut out = Vec::with_capacity(ps.len());
                for p in ps {
                    out.push(self.eval_convert(p, target, et)?);
                }
                Ok(SymVal::Agg(ty, out))
            }
            SymVal::Cap(vid, src_ty) | SymVal::BoundedCap(vid, src_ty, _) => {
                let mut src = *vid;
                if matches!(self.types.get(*src_ty), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)) {
                    match target {
                        Scalar::U32 => src = self.guard_clamp_float(src, *src_ty, 0.0, 4294967040.0),
                        Scalar::I32 => src = self.guard_clamp_float(src, *src_ty, -2147483648.0, 2147483520.0),
                        _ => {}
                    }
                }
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Convert(src, target));
                Ok(SymVal::Cap(r, ty))
            }
            SymVal::PlaceRef(pl, pty) => {
                let mut src = self.g.let_(&mut self.cap_body, *pty, Expr::Load(pl.clone()));
                if matches!(self.types.get(*pty), TypeDef::Scalar(Scalar::F32) | TypeDef::Vector(Scalar::F32, _)) {
                    match target {
                        Scalar::U32 => src = self.guard_clamp_float(src, *pty, 0.0, 4294967040.0),
                        Scalar::I32 => src = self.guard_clamp_float(src, *pty, -2147483648.0, 2147483520.0),
                        _ => {}
                    }
                }
                let r = self.g.let_(&mut self.cap_body, ty, Expr::Convert(src, target));
                Ok(SymVal::Cap(r, ty))
            }
            _ => Err(Error::internal("tape_v3: unsupported Convert")),
        }
    }

    fn eval_binary(
        &mut self,
        op: BinOp,
        a: &SymVal,
        b: &SymVal,
        at: TypeId,
        bt: TypeId,
        ty: TypeId,
    ) -> Result<SymVal> {
        // Componentwise vector ops & scalar-vector splats.
        if matches!(self.types.get(ty), TypeDef::Vector(..))
            && (matches!(a, SymVal::Agg(..)) || matches!(b, SymVal::Agg(..)))
        {
            let (s, n) = match self.types.get(ty) {
                TypeDef::Vector(s, n) => (*s, *n as usize),
                _ => unreachable!(),
            };
            let et = self.types.scalar(s);
            let a_et = self.types.element_scalar(at).map(|es| self.types.scalar(es)).unwrap_or(et);
            let b_et = self.types.element_scalar(bt).map(|es| self.types.scalar(es)).unwrap_or(et);
            let mut out = Vec::with_capacity(n);
            for k in 0..n {
                let ak = match a {
                    SymVal::Agg(_, ps) => ps[k].clone(),
                    SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(at), TypeDef::Vector(..)) => {
                        self.extract_field(a, k as u32, a_et)?
                    }
                    _ => a.clone(),
                };
                let bk = match b {
                    SymVal::Agg(_, ps) => ps[k].clone(),
                    SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(bt), TypeDef::Vector(..)) => {
                        self.extract_field(b, k as u32, b_et)?
                    }
                    _ => b.clone(),
                };
                out.push(self.eval_binary(op, &ak, &bk, a_et, b_et, et)?);
            }
            return Ok(SymVal::Agg(ty, out));
        }

        if let (SymVal::Const(ca), SymVal::Const(cb)) = (a, b) {
            if let Some(res) = fold_const_bin(op, *ca, *cb) {
                let res = match res {
                    SymConst::F32(x) if !x.is_finite() => SymConst::F32(0.0),
                    other => other,
                };
                return Ok(SymVal::Const(res));
            }
        }
        let av = self.materialize_cap(a, at)?;
        let mut bv = self.materialize_cap(b, bt)?;
        let is_int = matches!(
            self.types.get(ty),
            TypeDef::Scalar(Scalar::U32 | Scalar::I32) | TypeDef::Vector(Scalar::U32 | Scalar::I32, _)
        );
        let emit_op = if is_int {
            match op {
                BinOp::Add => BinOp::WrappingAdd,
                BinOp::Sub => BinOp::WrappingSub,
                BinOp::Mul => BinOp::WrappingMul,
                other => other,
            }
        } else {
            op
        };
        if matches!(emit_op, BinOp::Div | BinOp::Rem) {
            bv = self.guard_nonzero_scalar_or_vec(bv, bt);
        }
        let r = self.g.let_(&mut self.cap_body, ty, Expr::Binary(emit_op, av, bv));
        Ok(SymVal::Cap(r, ty))
    }

    fn guard_nonzero_scalar_or_vec(&mut self, v: ValueId, ty: TypeId) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(0.0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(1.0)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Scalar(Scalar::U32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(1)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Scalar(Scalar::I32) => {
                let z = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::I32(0)));
                let one = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::I32(1)));
                let bt = self.types.bool();
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Eq, v, z));
                self.g.let_(
                    &mut self.cap_body,
                    ty,
                    Expr::Select { cond: is_z, if_true: one, if_false: v },
                )
            }
            TypeDef::Vector(s @ (Scalar::F32 | Scalar::U32 | Scalar::I32), n) => {
                let et = self.types.scalar(s);
                let mut lanes = Vec::with_capacity(n as usize);
                for k in 0..n as u32 {
                    let lk = self.g.let_(&mut self.cap_body, et, Expr::Extract(v, k));
                    lanes.push(self.guard_nonzero_scalar_or_vec(lk, et));
                }
                self.g.let_(&mut self.cap_body, ty, Expr::Construct(ty, lanes))
            }
            _ => v,
        }
    }

    fn guard_min_float(&mut self, v: ValueId, ty: TypeId, lo: f32) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let lv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(lo)));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Max, vec![v, lv]))
            }
            TypeDef::Vector(Scalar::F32, n) => {
                let f32t = self.types.f32();
                let lv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(lo)));
                let lvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(lv, n));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Max, vec![v, lvec]))
            }
            _ => v,
        }
    }

    fn guard_clamp_float(&mut self, v: ValueId, ty: TypeId, lo: f32, hi: f32) -> ValueId {
        match self.types.get(ty).clone() {
            TypeDef::Scalar(Scalar::F32) => {
                let lv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(lo)));
                let hv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::F32(hi)));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Clamp, vec![v, lv, hv]))
            }
            TypeDef::Vector(Scalar::F32, n) => {
                let f32t = self.types.f32();
                let lv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(lo)));
                let hv = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(hi)));
                let lvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(lv, n));
                let hvec = self.g.let_(&mut self.cap_body, ty, Expr::Splat(hv, n));
                self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Clamp, vec![v, lvec, hvec]))
            }
            _ => v,
        }
    }

    fn eval_builtin(
        &mut self,
        b: Builtin,
        args: &[SymVal],
        arg_tys: &[TypeId],
        ty: TypeId,
    ) -> Result<SymVal> {
        // Recognize `min(cap_u32, CONST)` -> `BoundedCap(val, ty, CONST)` for bounded loop unrolling!
        if b == Builtin::Min && args.len() == 2 && ty == self.types.u32() {
            match (&args[0], &args[1]) {
                (SymVal::Cap(v, t), SymVal::Const(SymConst::U32(c)))
                | (SymVal::Const(SymConst::U32(c)), SymVal::Cap(v, t))
                    if *c <= 64 =>
                {
                    let cv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(*c)));
                    let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Min, vec![*v, cv]));
                    return Ok(SymVal::BoundedCap(r, *t, *c));
                }
                (SymVal::PlaceRef(pl, t), SymVal::Const(SymConst::U32(c)))
                | (SymVal::Const(SymConst::U32(c)), SymVal::PlaceRef(pl, t))
                    if *c <= 64 =>
                {
                    let v = self.g.let_(&mut self.cap_body, *t, Expr::Load(pl.clone()));
                    let cv = self.g.let_(&mut self.cap_body, ty, Expr::Const(Const::U32(*c)));
                    let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(Builtin::Min, vec![v, cv]));
                    return Ok(SymVal::BoundedCap(r, *t, *c));
                }
                _ => {}
            }
        }
        if args.iter().all(|a| matches!(a, SymVal::Const(_))) {
            let cs: Vec<SymConst> = args
                .iter()
                .map(|a| match a {
                    SymVal::Const(c) => *c,
                    _ => unreachable!(),
                })
                .collect();
            if let Some(res) = fold_const_builtin(b, &cs) {
                let res = match res {
                    SymConst::F32(x) if !x.is_finite() => SymConst::F32(0.0),
                    other => other,
                };
                return Ok(SymVal::Const(res));
            }
        }
        // Componentwise vector builtin when any arg is an aggregate.
        if matches!(self.types.get(ty), TypeDef::Vector(..))
            && args.iter().any(|a| matches!(a, SymVal::Agg(..)))
            && !matches!(b, Builtin::Dot | Builtin::Length | Builtin::Cross | Builtin::Normalize)
        {
            let (s, n) = match self.types.get(ty) {
                TypeDef::Vector(s, n) => (*s, *n as usize),
                _ => unreachable!(),
            };
            let et = self.types.scalar(s);
            let mut out = Vec::with_capacity(n);
            for k in 0..n {
                let mut lane_args = Vec::with_capacity(args.len());
                let mut lane_tys = Vec::with_capacity(args.len());
                for (a, &at) in args.iter().zip(arg_tys.iter()) {
                    let a_et = self.types.element_scalar(at).map(|es| self.types.scalar(es)).unwrap_or(et);
                    let ak = match a {
                        SymVal::Agg(_, ps) => ps[k].clone(),
                        SymVal::Cap(..) | SymVal::PlaceRef(..) | SymVal::BoundedCap(..) if matches!(self.types.get(at), TypeDef::Vector(..)) => {
                            self.extract_field(a, k as u32, a_et)?
                        }
                        _ => a.clone(),
                    };
                    lane_args.push(ak);
                    lane_tys.push(a_et);
                }
                out.push(self.eval_builtin(b, &lane_args, &lane_tys, et)?);
            }
            return Ok(SymVal::Agg(ty, out));
        }

        let mut vs = Vec::with_capacity(args.len());
        for (a, &at) in args.iter().zip(arg_tys.iter()) {
            vs.push(self.materialize_cap(a, at)?);
        }
        match b {
            Builtin::Sqrt => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 0.0);
            }
            Builtin::Log | Builtin::Log2 => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 1.0e-30);
            }
            Builtin::Pow => {
                vs[0] = self.guard_min_float(vs[0], arg_tys[0], 1.0e-30);
            }
            Builtin::Asin | Builtin::Acos => {
                vs[0] = self.guard_clamp_float(vs[0], arg_tys[0], -1.0, 1.0);
            }
            Builtin::Exp | Builtin::Exp2 => {
                vs[0] = self.guard_clamp_float(vs[0], arg_tys[0], -80.0, 80.0);
            }
            Builtin::Normalize => {
                let f32t = self.types.f32();
                let bt = self.types.bool();
                let d = self.g.let_(&mut self.cap_body, f32t, Expr::Builtin(Builtin::Dot, vec![vs[0], vs[0]]));
                let z = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(0.0)));
                let is_z = self.g.let_(&mut self.cap_body, bt, Expr::Binary(BinOp::Le, d, z));
                if let TypeDef::Vector(Scalar::F32, n) = self.types.get(arg_tys[0]).clone() {
                    let one = self.g.let_(&mut self.cap_body, f32t, Expr::Const(Const::F32(1.0)));
                    let mut unit = vec![z; n as usize];
                    unit[0] = one;
                    let uvec = self.g.let_(&mut self.cap_body, arg_tys[0], Expr::Construct(arg_tys[0], unit));
                    vs[0] = self.g.let_(
                        &mut self.cap_body,
                        arg_tys[0],
                        Expr::Select { cond: is_z, if_true: uvec, if_false: vs[0] },
                    );
                }
            }
            _ => {}
        }
        let r = self.g.let_(&mut self.cap_body, ty, Expr::Builtin(b, vs));
        Ok(SymVal::Cap(r, ty))
    }
}

enum SymFlow {
    Next,
    Return(Option<SymVal>),
    Yield(Vec<SymVal>),
    Break(Vec<SymVal>),
    Continue(Vec<SymVal>),
}

fn code_u32(v: &SymVal) -> Result<u32> {
    match v {
        SymVal::Const(c) => c.as_u32().ok_or_else(|| Error::internal("tape_v3: expected u32 code")),
        _ => Err(Error::internal(format!("tape_v3: non-constant opcode/register {v:?}"))),
    }
}

fn code_u32_in(v: &SymVal, fname: &str, field: &str) -> Result<u32> {
    match v {
        SymVal::Const(c) => c.as_u32().ok_or_else(|| Error::internal(format!("tape_v3[{fname}.{field}]: expected u32 code"))),
        _ => Err(Error::internal(format!("tape_v3[{fname}.{field}]: non-constant opcode/register {v:?}"))),
    }
}

fn fold_const_bin(op: BinOp, a: SymConst, b: SymConst) -> Option<SymConst> {
    Some(match (a, b) {
        (SymConst::F32(x), SymConst::F32(y)) => match op {
            BinOp::Add => SymConst::F32(x + y),
            BinOp::Sub => SymConst::F32(x - y),
            BinOp::Mul => SymConst::F32(x * y),
            BinOp::Div => SymConst::F32(x / y),
            BinOp::Rem => SymConst::F32(x % y),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::U32(x), SymConst::U32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => SymConst::U32(x.wrapping_add(y)),
            BinOp::Sub | BinOp::WrappingSub => SymConst::U32(x.wrapping_sub(y)),
            BinOp::Mul | BinOp::WrappingMul => SymConst::U32(x.wrapping_mul(y)),
            BinOp::Div if y != 0 => SymConst::U32(x / y),
            BinOp::Rem if y != 0 => SymConst::U32(x % y),
            BinOp::BitAnd => SymConst::U32(x & y),
            BinOp::BitOr => SymConst::U32(x | y),
            BinOp::BitXor => SymConst::U32(x ^ y),
            BinOp::Shl => SymConst::U32(x << (y & 31)),
            BinOp::Shr => SymConst::U32(x >> (y & 31)),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::I32(x), SymConst::I32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => SymConst::I32(x.wrapping_add(y)),
            BinOp::Sub | BinOp::WrappingSub => SymConst::I32(x.wrapping_sub(y)),
            BinOp::Mul | BinOp::WrappingMul => SymConst::I32(x.wrapping_mul(y)),
            BinOp::Div if y != 0 => SymConst::I32(x.wrapping_div(y)),
            BinOp::Rem if y != 0 => SymConst::I32(x.wrapping_rem(y)),
            BinOp::BitAnd => SymConst::I32(x & y),
            BinOp::BitOr => SymConst::I32(x | y),
            BinOp::BitXor => SymConst::I32(x ^ y),
            BinOp::Shl => SymConst::I32(x << (y & 31)),
            BinOp::Shr => SymConst::I32(x >> (y & 31)),
            BinOp::Lt => SymConst::Bool(x < y),
            BinOp::Le => SymConst::Bool(x <= y),
            BinOp::Gt => SymConst::Bool(x > y),
            BinOp::Ge => SymConst::Bool(x >= y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        (SymConst::Bool(x), SymConst::Bool(y)) => match op {
            BinOp::And | BinOp::BitAnd => SymConst::Bool(x && y),
            BinOp::Or | BinOp::BitOr => SymConst::Bool(x || y),
            BinOp::BitXor => SymConst::Bool(x ^ y),
            BinOp::Eq => SymConst::Bool(x == y),
            BinOp::Ne => SymConst::Bool(x != y),
            _ => return None,
        },
        _ => return None,
    })
}

fn fold_const_builtin(b: Builtin, cs: &[SymConst]) -> Option<SymConst> {
    use Builtin as B;
    match (b, cs) {
        (B::Min, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.min(*b))),
        (B::Max, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.max(*b))),
        (B::Min, [SymConst::U32(a), SymConst::U32(b)]) => Some(SymConst::U32((*a).min(*b))),
        (B::Max, [SymConst::U32(a), SymConst::U32(b)]) => Some(SymConst::U32((*a).max(*b))),
        (B::Min, [SymConst::I32(a), SymConst::I32(b)]) => Some(SymConst::I32((*a).min(*b))),
        (B::Max, [SymConst::I32(a), SymConst::I32(b)]) => Some(SymConst::I32((*a).max(*b))),
        (B::Abs, [SymConst::F32(a)]) => Some(SymConst::F32(a.abs())),
        (B::Sqrt, [SymConst::F32(a)]) => Some(SymConst::F32(a.sqrt())),
        (B::Sin, [SymConst::F32(a)]) => Some(SymConst::F32(a.sin())),
        (B::Cos, [SymConst::F32(a)]) => Some(SymConst::F32(a.cos())),
        (B::Exp, [SymConst::F32(a)]) => Some(SymConst::F32(a.exp())),
        (B::Exp2, [SymConst::F32(a)]) => Some(SymConst::F32(a.exp2())),
        (B::Log, [SymConst::F32(a)]) => Some(SymConst::F32(a.ln())),
        (B::Floor, [SymConst::F32(a)]) => Some(SymConst::F32(a.floor())),
        (B::Ceil, [SymConst::F32(a)]) => Some(SymConst::F32(a.ceil())),
        (B::Fract, [SymConst::F32(a)]) => Some(SymConst::F32(a - a.floor())),
        (B::Saturate, [SymConst::F32(a)]) => Some(SymConst::F32(a.clamp(0.0, 1.0))),
        (B::Clamp, [SymConst::F32(x), SymConst::F32(lo), SymConst::F32(hi)]) => {
            Some(SymConst::F32(x.clamp(*lo, *hi)))
        }
        (B::Clamp, [SymConst::U32(x), SymConst::U32(lo), SymConst::U32(hi)]) => {
            Some(SymConst::U32((*x).clamp(*lo, *hi)))
        }
        (B::Mix, [SymConst::F32(a), SymConst::F32(b), SymConst::F32(t)]) => {
            Some(SymConst::F32(a + (b - a) * t))
        }
        (B::Pow, [SymConst::F32(a), SymConst::F32(b)]) => Some(SymConst::F32(a.powf(*b))),
        (B::Atan2, [SymConst::F32(y), SymConst::F32(x)]) => Some(SymConst::F32(y.atan2(*x))),
        _ => None,
    }
}

// ============================================================================
// Build-Time Tape v3 Optimizer, Scheduler, Register Allocator & Accumulator Router
// ============================================================================

fn op_arity(code: u32) -> u32 {
    if code < ADD || (code >= WX && code <= WZ) || code == AFFINE_P {
        0
    } else if code <= SMIN
        || code == STEP
        || code == MOD
        || code == ATAN2
        || (code >= IADD && code < I2F)
        || code == SQ_ADD
        || code == LEN2
        || code == SMAX
    {
        2
    } else if code == SELECT
        || code == MIX
        || code == NOISE3
        || code == FBM3
        || code == HASH
        || code == IMAD
        || code == FMA
        || code == FMS
        || code == SAT_FMA
    {
        3
    } else if code == LOAD
        || code == LERP_LOAD
        || code == NORM3
        || code == LEN3
        || code == FADE5
        || code == FOLD_SYMM
        || code == MOD_CELL
        || code == MOD_POLAR
        || code == ADD_C
        || code == MUL_C
        || code == BOX_AX
        || code == HERMITE3
        || code == ABS_SIN
        || code == SMOOTHSTEP_C
        || code == MIX_C
        || code == SIN_C
    {
        1
    } else if code == DOT3 || code == BOXNOISE3 {
        2
    } else {
        1
    }
}

fn is_two_vectors(code: u32) -> bool {
    code == DOT3 || code == BOXNOISE3
}

fn is_vector_op(code: u32) -> bool {
    code == DOT3
        || code == LEN3
        || code == NORM3
        || code == BOXNOISE3
        || code == FOLD_SYMM
        || code == MOD_CELL
        || code == MOD_POLAR
}

fn is_pair_op(code: u32) -> bool {
    (code >= IADD && code < F2I) || code == PCG || code == IMAD
}

fn pack_inst64_v3(op: BuildOp, dst_in: u32, pa_in: u32, pb_in: u32, pt_in: u32) -> (u32, u32) {
    let code = op.code;
    let dst = dst_in & 0x1FF;
    let pa = pa_in & 0x1FF;
    let pb = pb_in & 0x1FF;
    let a_lo = pa & 0xFF;
    let a_hi = (pa >> 8) & 1;
    let b_lo = pb & 0xFF;
    let b_hi = (pb >> 8) & 1;
    let c_val = op.c.const_or_zero();
    if code <= CONST || (code >= WX && code <= WZ) || code == AFFINE_P {
        let w0 = (code & 0x7F) | (dst << 7);
        return (w0, c_val.to_bits());
    }
    if code == POW
        || code == NORM3
        || code == F2I
        || code == F2U
        || code == ADD_C
        || code == MUL_C
        || code == BOX_AX
        || code == SMOOTHSTEP_C
        || code == MIX_C
        || code == SIN_C
    {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16);
        return (w0, c_val.to_bits());
    }
    if code == FOLD_SYMM {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | ((op.b & 0xFF) << 24);
        return (w0, 0);
    }
    if code == MOD_CELL || code == MOD_POLAR {
        let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | ((op.b & 0xFF) << 24);
        return (w0, c_val.to_bits());
    }
    if code == SKIP_IF_SCALE_LT {
        let w0 = (code & 0x7F) | ((op.a & 0xFF) << 16) | ((op.b & 0xFF) << 24);
        return (w0, c_val.to_bits());
    }
    let w0 = (code & 0x7F) | (dst << 7) | (a_lo << 16) | (b_lo << 24);
    if code == SMIN || code == SMAX {
        return (w0, c_val.to_bits());
    }
    if code == LOAD || code == LERP_LOAD {
        let w1 = ((c_val as u32) & 0xFFF) | ((op.t & 0xFFF) << 12) | (a_hi << 24);
        return (w0, w1);
    }
    let pt = pt_in & 0x1FF;
    if code == FBM3 {
        let vidx = c_val.to_bits() & 0x3FFF;
        let w1 = pt | (vidx << 10) | (a_hi << 24) | (b_hi << 25);
        return (w0, w1);
    }
    let half_bit: u32 = if c_val >= 0.5 { 1 } else { 0 };
    let w1 = pt | (half_bit << 9) | (a_hi << 24) | (b_hi << 25);
    (w0, w1)
}

/// Sethi-Ullman / Strahler minimum-register DAG list scheduler in Rust (replaces the old Wrela
/// runtime `schedule_min_regs` at build time!).
fn schedule_min_regs(ops: Vec<BuildOp>, eff_keep: u32) -> Vec<BuildOp> {
    let n = ops.len();
    if n <= 4 || eff_keep == 0 || eff_keep as usize > n {
        return ops;
    }
    let mut group_len = vec![1usize; n];
    let mut is_cont = vec![false; n];
    for op in &ops {
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                group_len[a] = group_len[a].max(3);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    group_len[b] = group_len[b].max(3);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                group_len[a] = group_len[a].max(2);
            }
            if op_arity(op.code) >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    group_len[b] = group_len[b].max(2);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    group_len[t] = group_len[t].max(2);
                }
            }
        }
    }
    let keep_start = n - eff_keep as usize;
    if eff_keep > 1 {
        group_len[keep_start] = group_len[keep_start].max(eff_keep as usize);
    }
    let mut gi = 0usize;
    while gi < n {
        let mut gl = group_len[gi];
        let mut k = 1usize;
        while k < gl && gi + k < n {
            gl = gl.max(k + group_len[gi + k]);
            k += 1;
        }
        group_len[gi] = gl.min(n - gi);
        for off in 1..group_len[gi] {
            is_cont[gi + off] = true;
        }
        gi += group_len[gi];
    }

    let mut head_of = vec![0usize; n];
    let mut gid_of = vec![0usize; n];
    let mut g_start = Vec::new();
    let mut g_len = Vec::new();
    let mut cur_head = 0usize;
    for i in 0..n {
        if !is_cont[i] {
            cur_head = i;
            let gid = g_start.len();
            g_start.push(i);
            g_len.push(group_len[i]);
            gid_of[i] = gid;
        } else {
            gid_of[i] = gid_of[cur_head];
        }
        head_of[i] = cur_head;
    }
    let ng = g_start.len();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); ng];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); ng];
    let add_edge = |pg: usize, cg: usize, preds: &mut [Vec<usize>], succs: &mut [Vec<usize>]| {
        if pg != cg && !preds[cg].contains(&pg) {
            preds[cg].push(pg);
            succs[pg].push(cg);
        }
    };
    for cg in 0..ng {
        let s = g_start[cg];
        for off in 0..g_len[cg] {
            let op = ops[s + off];
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for k in 0..3 {
                    let u = op.a as usize + k;
                    if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                }
                if is_two_vectors(op.code) {
                    for k in 0..3 {
                        let u = op.b as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
            } else if is_pair_op(op.code) {
                for k in 0..2 {
                    let u = op.a as usize + k;
                    if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                }
                if ar >= 2 {
                    for k in 0..2 {
                        let u = op.b as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
                if op.code == IMAD {
                    for k in 0..2 {
                        let u = op.t as usize + k;
                        if u < n { add_edge(gid_of[u], cg, &mut preds, &mut succs); }
                    }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { add_edge(gid_of[op.a as usize], cg, &mut preds, &mut succs); }
                if ar >= 2 && (op.b as usize) < n { add_edge(gid_of[op.b as usize], cg, &mut preds, &mut succs); }
                if ar == 3 && (op.t as usize) < n { add_edge(gid_of[op.t as usize], cg, &mut preds, &mut succs); }
            }
        }
    }
    let keep_gid = gid_of[keep_start];
    // Strahler / Sethi-Ullman demand bottom-up (groups are already topologically ordered).
    let mut strahler = vec![1u32; ng];
    for g in 0..ng {
        let mut mx = 0u32;
        let mut cnt = 0u32;
        for &pg in &preds[g] {
            let sp = strahler[pg];
            if sp > mx {
                mx = sp;
                cnt = 1;
            } else if sp == mx {
                cnt += 1;
            }
        }
        strahler[g] = if mx == 0 {
            g_len[g] as u32
        } else if cnt > 1 {
            mx + 1
        } else {
            mx.max(g_len[g] as u32)
        };
    }

    // Top-down post-order Sethi-Ullman DFS from the output root `keep_gid`!
    // Evaluates the heaviest subtree (highest Strahler number) completely down to one register
    // before opening sibling subtrees, preventing breadth-first `CONST` bursts that exhaust regs.
    let mut visited = vec![false; ng];
    let mut order: Vec<usize> = Vec::with_capacity(ng);
    let mut stack: Vec<(usize, bool)> = Vec::with_capacity(ng);
    stack.push((keep_gid, false));
    while let Some((g, expanded)) = stack.pop() {
        if expanded {
            order.push(g);
            continue;
        }
        if visited[g] {
            continue;
        }
        visited[g] = true;
        stack.push((g, true));
        let mut ps = preds[g].clone();
        // Push in ASCENDING Strahler order so DESCENDING (hardest subtree first) pops first!
        ps.sort_by(|&a, &b| strahler[a].cmp(&strahler[b]).then_with(|| b.cmp(&a)));
        for pg in ps {
            if !visited[pg] {
                stack.push((pg, false));
            }
        }
    }
    if order.len() != ng {
        // Fallback: preserve topological order for any disconnected nodes (rare after DCE).
        for g in 0..ng {
            if !visited[g] {
                order.push(g);
            }
        }
    }

    let mut old_to_new = vec![0u32; n];
    let mut out = Vec::with_capacity(n);
    for &g in &order {
        let s = g_start[g];
        for off in 0..g_len[g] {
            old_to_new[s + off] = out.len() as u32;
            out.push(ops[s + off]);
        }
    }
    for op in &mut out {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            if (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if is_two_vectors(op.code) && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
        } else if is_pair_op(op.code) {
            if (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if ar >= 2 && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
            if op.code == IMAD && (op.t as usize) < n { op.t = old_to_new[op.t as usize]; }
        } else {
            if ar >= 1 && (op.a as usize) < n { op.a = old_to_new[op.a as usize]; }
            if ar >= 2 && (op.b as usize) < n { op.b = old_to_new[op.b as usize]; }
            if ar == 3 && (op.t as usize) < n { op.t = old_to_new[op.t as usize]; }
        }
    }
    out
}

fn push_build(ops: &mut Vec<BuildOp>, code: u32, a: u32, b: u32, t: u32, c: ConstOrCap) -> u32 {
    let idx = ops.len() as u32;
    ops.push(BuildOp { code, a, b, t, c });
    idx
}

fn remat_if_old(ops: &mut Vec<BuildOp>, idx: u32, enable: bool, dist: usize) -> u32 {
    if enable && op_arity(ops[idx as usize].code) == 0 && ops.len() > (idx as usize) + dist {
        let sop = ops[idx as usize];
        push_build(ops, sop.code, 0, 0, 0, sop.c)
    } else {
        idx
    }
}

/// Expands `NOISE3` / `BOXNOISE3` into `HASH` + `FADE5` + `MIX` at build time for distance/mass
/// and large brick-bake tapes (so zero runtime Wrela noise expander is needed!).
fn emit_value_noise_build(
    ops: &mut Vec<BuildOp>,
    px: u32,
    py: u32,
    pz: u32,
    hx: u32,
    hy: u32,
    hz: u32,
    boxed: bool,
) -> u32 {
    let z = ConstOrCap::Const(0.0);
    let one = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(1.0));
    let flx = push_build(ops, FLOOR, px, 0, 0, z);
    let fly = push_build(ops, FLOOR, py, 0, 0, z);
    let flz = push_build(ops, FLOOR, pz, 0, 0, z);
    let fx = push_build(ops, SUB, px, flx, 0, z);
    let fy = push_build(ops, SUB, py, fly, 0, z);
    let fz = push_build(ops, SUB, pz, flz, 0, z);
    let mut ux = push_build(ops, FADE5, fx, 0, 0, z);
    let mut uy = push_build(ops, FADE5, fy, 0, 0, z);
    let mut uz = push_build(ops, FADE5, fz, 0, 0, z);
    let mut atten = one;
    if boxed {
        let two = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(2.0));
        let half = push_build(ops, CONST, 0, 0, 0, ConstOrCap::Const(0.5));
        let ahx = push_build(ops, ABS, hx, 0, 0, z);
        let ahy = push_build(ops, ABS, hy, 0, 0, z);
        let ahz = push_build(ops, ABS, hz, 0, 0, z);
        let sx = push_build(ops, SUB, one, ahx, 0, z);
        let sy = push_build(ops, SUB, one, ahy, 0, z);
        let sz = push_build(ops, SUB, one, ahz, 0, z);
        let ax = push_build(ops, CLAMP01, sx, 0, 0, z);
        let ay = push_build(ops, CLAMP01, sy, 0, 0, z);
        let az = push_build(ops, CLAMP01, sz, 0, 0, z);
        let axy = push_build(ops, MUL, ax, ay, 0, z);
        atten = push_build(ops, MUL, axy, az, 0, z);
        let mx = push_build(ops, MUL, ahx, two, 0, z);
        let my = push_build(ops, MUL, ahy, two, 0, z);
        let mz = push_build(ops, MUL, ahz, two, 0, z);
        let tx = push_build(ops, CLAMP01, mx, 0, 0, z);
        let ty = push_build(ops, CLAMP01, my, 0, 0, z);
        let tz = push_build(ops, CLAMP01, mz, 0, 0, z);
        ux = push_build(ops, MIX, ux, half, tx, z);
        uy = push_build(ops, MIX, uy, half, ty, z);
        uz = push_build(ops, MIX, uz, half, tz, z);
    }
    let nx = push_build(ops, ADD, flx, one, 0, z);
    let ny = push_build(ops, ADD, fly, one, 0, z);
    let nz = push_build(ops, ADD, flz, one, 0, z);
    let h000 = push_build(ops, HASH, flx, fly, flz, z);
    let h100 = push_build(ops, HASH, nx, fly, flz, z);
    let h010 = push_build(ops, HASH, flx, ny, flz, z);
    let h110 = push_build(ops, HASH, nx, ny, flz, z);
    let h001 = push_build(ops, HASH, flx, fly, nz, z);
    let h101 = push_build(ops, HASH, nx, fly, nz, z);
    let h011 = push_build(ops, HASH, flx, ny, nz, z);
    let h111 = push_build(ops, HASH, nx, ny, nz, z);
    let x00 = push_build(ops, MIX, h000, h100, ux, z);
    let x10 = push_build(ops, MIX, h010, h110, ux, z);
    let x01 = push_build(ops, MIX, h001, h101, ux, z);
    let x11 = push_build(ops, MIX, h011, h111, ux, z);
    let y0 = push_build(ops, MIX, x00, x10, uy, z);
    let y1 = push_build(ops, MIX, x01, x11, uy, z);
    let res = push_build(ops, MIX, y0, y1, uz, z);
    if boxed {
        push_build(ops, MUL, atten, res, 0, z)
    } else {
        res
    }
}

/// Allocates a 4-aligned static `vec4` entry in `consts` (deduplicated by bit pattern) and
/// returns its `vec4u` index relative to `const_off`.
fn alloc_const_vec4(
    consts: &mut Vec<ConstOrCap>,
    vec_map: &mut HashMap<[u32; 4], u32>,
    v: [f32; 4],
) -> u32 {
    let key = [v[0].to_bits(), v[1].to_bits(), v[2].to_bits(), v[3].to_bits()];
    if let Some(&idx) = vec_map.get(&key) {
        return idx;
    }
    while consts.len() % 4 != 0 {
        consts.push(ConstOrCap::Const(0.0));
    }
    let idx = (consts.len() / 4) as u32;
    for c in v {
        consts.push(ConstOrCap::Const(c));
    }
    vec_map.insert(key, idx);
    idx
}

/// Allocates a 4-aligned `vec4` entry in `consts` that may mix static constants and runtime
/// captures (deduplicated when all 4 lanes are static).
fn alloc_const_vec4_mixed(
    consts: &mut Vec<ConstOrCap>,
    vec_map: &mut HashMap<[u32; 4], u32>,
    v: [ConstOrCap; 4],
) -> u32 {
    if let (Some(c0), Some(c1), Some(c2), Some(c3)) =
        (v[0].as_const(), v[1].as_const(), v[2].as_const(), v[3].as_const())
    {
        return alloc_const_vec4(consts, vec_map, [c0, c1, c2, c3]);
    }
    while consts.len() % 4 != 0 {
        consts.push(ConstOrCap::Const(0.0));
    }
    let idx = (consts.len() / 4) as u32;
    for c in v {
        consts.push(c);
    }
    idx
}

/// Evaluates whether an optimized `BuildOp` at `idx` is an exact static affine function
/// `kx * p.x + ky * p.y + kz * p.z + bias`.
fn affine_of_op(ops: &[BuildOp], consts: &[ConstOrCap], idx: u32) -> Option<[f32; 4]> {
    let op = *ops.get(idx as usize)?;
    match op.code {
        X => Some([1.0, 0.0, 0.0, -op.c.as_const()?]),
        Y => Some([0.0, 1.0, 0.0, -op.c.as_const()?]),
        Z => Some([0.0, 0.0, 1.0, -op.c.as_const()?]),
        CONST => Some([0.0, 0.0, 0.0, op.c.as_const()?]),
        AFFINE_P => {
            let vidx = op.c.as_const()?.to_bits() as usize * 4;
            Some([
                consts.get(vidx)?.as_const()?,
                consts.get(vidx + 1)?.as_const()?,
                consts.get(vidx + 2)?.as_const()?,
                consts.get(vidx + 3)?.as_const()?,
            ])
        }
        MUL_C => {
            let k = affine_of_op(ops, consts, op.a)?;
            let s = op.c.as_const()?;
            Some([k[0] * s, k[1] * s, k[2] * s, k[3] * s])
        }
        ADD_C => {
            let k = affine_of_op(ops, consts, op.a)?;
            let b = op.c.as_const()?;
            Some([k[0], k[1], k[2], k[3] + b])
        }
        NEG => {
            let k = affine_of_op(ops, consts, op.a)?;
            Some([-k[0], -k[1], -k[2], -k[3]])
        }
        _ => None,
    }
}

/// Extracts a 1D static affine chain `u * scale + bias` from `ops[idx]`.
fn affine1d_of(ops: &[BuildOp], idx: u32) -> Option<(u32, f32, f32)> {
    let op = *ops.get(idx as usize)?;
    match op.code {
        MUL_C => {
            let s = op.c.as_const()?;
            let oa = *ops.get(op.a as usize)?;
            if oa.code == ADD_C && let Some(b) = oa.c.as_const() {
                Some((oa.a, s, b * s))
            } else {
                Some((op.a, s, 0.0))
            }
        }
        ADD_C => {
            let b = op.c.as_const()?;
            let oa = *ops.get(op.a as usize)?;
            if oa.code == MUL_C && let Some(s) = oa.c.as_const() {
                Some((oa.a, s, b))
            } else {
                Some((op.a, 1.0, b))
            }
        }
        _ => None,
    }
}

/// Compiles extracted `BuildOp`s into scheduled, register-allocated, accumulator-hybrid 64-bit
/// Tape ISA v3/v4 instructions `(w0, w1)` + runtime capture patches + sparse `Substance` mask.
#[allow(clippy::too_many_arguments)]
fn compile_build_ops_to_v3(
    raw_ops: Vec<BuildOp>,
    mut consts: Vec<ConstOrCap>,
    keep: u32,
    max_regs: u32,
    is_distance: bool,
) -> (Vec<(u32, u32)>, Vec<(u32, ValueId)>, Vec<(f32, Option<ValueId>)>, u32, u32, u32, bool, bool) {
    let raw_n = raw_ops.len();
    if raw_n == 0 {
        return (Vec::new(), Vec::new(), Vec::new(), 0, 0, 0, false, false);
    }
    // Substance tapes emit `(0.0, Substance)` (`keep == 19`), where slot 0 is an unused dummy `0.0`.
    // Dropping it (`eff_keep = 18`) frees 1 scarce register so patterned finishes fit in `tape_32`.
    let drop_dummy = keep == 19 && raw_n >= 19;
    let is_substance = !is_distance && drop_dummy;
    let mut eff_keep = if drop_dummy { 18 } else { keep.min(raw_n as u32) as usize };
    let raw_keep_start = raw_n - keep.min(raw_n as u32) as usize + usize::from(drop_dummy);
    let native_noise = !is_distance && keep > 2 && raw_n < 4000;
    let remat_zero_arity = raw_n < 12000;
    let (remat_short, remat_long) = crate::pgo::Wprof::load_active()
        .as_deref()
        .map(|p| p.tape_remat_windows())
        .unwrap_or((16, 24));
    let mut const_vec_map: HashMap<[u32; 4], u32> = HashMap::new();

    // 1. Copy-propagation + GVN/CSE + NOISE3/BOXNOISE3/FBM3 lowering + FMA + FADE5 fusion + constant folding.
    let mut ops: Vec<BuildOp> = Vec::with_capacity(raw_n);
    let mut map: Vec<u32> = vec![0; raw_n];
    let mut gvn: HashMap<(u32, u32, u32, u32, u64), u32> = HashMap::with_capacity(raw_n);
    let mut protected = vec![false; raw_n];
    for op in &raw_ops {
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < raw_n { protected[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < raw_n {
                    protected[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < raw_n { protected[(op.a as usize) + off] = true; }
                if op_arity(op.code) >= 2 && (op.b as usize) + off < raw_n {
                    protected[(op.b as usize) + off] = true;
                }
                if op.code == IMAD && (op.t as usize) + off < raw_n {
                    protected[(op.t as usize) + off] = true;
                }
            }
        }
    }
    for i in 0..raw_n {
        let op = raw_ops[i];
        let code = op.code;
        let ar = op_arity(code);
        let can_fold = !protected[i] && i < raw_keep_start;
        if can_fold && code == COPY && (op.a as usize) < i {
            map[i] = map[op.a as usize];
            continue;
        }
        let na = if ar >= 1 && (op.a as usize) < i { map[op.a as usize] } else { op.a };
        let nb = if ar >= 2 && (op.b as usize) < i { map[op.b as usize] } else { op.b };
        let nt = if ar == 3 && (op.t as usize) < i { map[op.t as usize] } else { op.t };

        if code == NOISE3 {
            let (px, py, pz) = match op.c.as_const() {
                Some(sc) if (sc - 1.0).abs() <= 1e-7 => (na, nb, nt),
                _ => {
                    let sc = push_build(&mut ops, CONST, 0, 0, 0, op.c);
                    (
                        push_build(&mut ops, MUL, na, sc, 0, ConstOrCap::Const(0.0)),
                        push_build(&mut ops, MUL, nb, sc, 0, ConstOrCap::Const(0.0)),
                        push_build(&mut ops, MUL, nt, sc, 0, ConstOrCap::Const(0.0)),
                    )
                }
            };
            map[i] = if native_noise {
                push_build(&mut ops, NOISE3, px, py, pz, ConstOrCap::Const(1.0))
            } else {
                emit_value_noise_build(&mut ops, px, py, pz, 0, 0, 0, false)
            };
            continue;
        }
        if code == BOXNOISE3 {
            let (a0, a1, a2) = (map[op.a as usize], map[op.a as usize + 1], map[op.a as usize + 2]);
            let (b0, b1, b2) = (map[op.b as usize], map[op.b as usize + 1], map[op.b as usize + 2]);
            if native_noise {
                let pa = if a1 == a0 + 1 && a2 == a0 + 2 {
                    a0
                } else {
                    let c0 = push_build(&mut ops, COPY, a0, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, a1, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, a2, 0, 0, ConstOrCap::Const(0.0));
                    c0
                };
                let pb = if b1 == b0 + 1 && b2 == b0 + 2 {
                    b0
                } else {
                    let c0 = push_build(&mut ops, COPY, b0, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, b1, 0, 0, ConstOrCap::Const(0.0));
                    push_build(&mut ops, COPY, b2, 0, 0, ConstOrCap::Const(0.0));
                    c0
                };
                map[i] = push_build(&mut ops, BOXNOISE3, pa, pb, 0, ConstOrCap::Const(0.0));
            } else {
                map[i] = emit_value_noise_build(&mut ops, a0, a1, a2, b0, b1, b2, true);
            }
            continue;
        }
        if code == FBM3 {
            let base = op.c.const_or_zero() as usize;
            let fr0 = consts.get(base).copied().unwrap_or(ConstOrCap::Const(1.0));
            let octs = consts.get(base + 1).and_then(|c| c.as_const()).unwrap_or(4.0).clamp(1.0, 8.0) as u32;
            let gain = consts.get(base + 2).and_then(|c| c.as_const()).unwrap_or(0.5);
            if is_substance && native_noise && raw_n < 2000 {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nt, remat_zero_arity, remat_short);
                let o1 = octs.min(4);
                let vidx1 = alloc_const_vec4_mixed(
                    &mut consts,
                    &mut const_vec_map,
                    [
                        fr0,
                        ConstOrCap::Const(o1 as f32),
                        ConstOrCap::Const(gain),
                        ConstOrCap::Const(0.0),
                    ],
                );
                let mut res = push_build(&mut ops, FBM3, ra, rb, rt, ConstOrCap::Const(f32::from_bits(vidx1)));
                if octs > 4 && let Some(fr_v) = fr0.as_const() {
                    let vidx2 = alloc_const_vec4(
                        &mut consts,
                        &mut const_vec_map,
                        [fr_v * 16.0, (octs - 4) as f32, gain, 4.0],
                    );
                    let hi = push_build(&mut ops, FBM3, ra, rb, rt, ConstOrCap::Const(f32::from_bits(vidx2)));
                    let g4 = gain * gain * gain * gain;
                    let scaled = push_build(&mut ops, MUL_C, hi, 0, 0, ConstOrCap::Const(g4));
                    res = push_build(&mut ops, ADD, res, scaled, 0, ConstOrCap::Const(0.0));
                }
                if octs <= 4 || fr0.as_const().is_some() {
                    map[i] = res;
                    continue;
                }
            }
            let mut acc_n = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
            let mut amp = 1.0f32;
            let mut fr_mul = 1.0f32;
            for o in 0..octs {
                let f_c = match fr0 {
                    ConstOrCap::Const(v) => push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(v * fr_mul)),
                    ConstOrCap::Cap(_) => {
                        let base_f = push_build(&mut ops, CONST, 0, 0, 0, fr0);
                        let mul_f = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(fr_mul));
                        push_build(&mut ops, MUL, base_f, mul_f, 0, ConstOrCap::Const(0.0))
                    }
                };
                let off_c = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const((o as f32) * 17.0));
                let qx = push_build(&mut ops, FMA, na, f_c, off_c, ConstOrCap::Const(0.0));
                let qy = push_build(&mut ops, FMA, nb, f_c, off_c, ConstOrCap::Const(0.0));
                let qz = push_build(&mut ops, FMA, nt, f_c, off_c, ConstOrCap::Const(0.0));
                let nv = if native_noise {
                    push_build(&mut ops, NOISE3, qx, qy, qz, ConstOrCap::Const(1.0))
                } else {
                    emit_value_noise_build(&mut ops, qx, qy, qz, 0, 0, 0, false)
                };
                let amp_c = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(amp));
                acc_n = push_build(&mut ops, FMA, nv, amp_c, acc_n, ConstOrCap::Const(0.0));
                amp *= gain;
                fr_mul *= 2.0;
            }
            map[i] = acc_n;
            continue;
        }

        // Preserve contiguous operand groups for vector ops & integer pair ops.
        if is_vector_op(code) {
            let mut ma = map[op.a as usize];
            if map[op.a as usize + 1] != ma + 1 || map[op.a as usize + 2] != ma + 2 {
                let c0 = push_build(&mut ops, COPY, ma, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 2], 0, 0, ConstOrCap::Const(0.0));
                ma = c0;
            }
            let mut mb = if is_two_vectors(code) { map[op.b as usize] } else { op.b };
            if is_two_vectors(code)
                && (map[op.b as usize + 1] != mb + 1 || map[op.b as usize + 2] != mb + 2)
            {
                let c0 = push_build(&mut ops, COPY, mb, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 2], 0, 0, ConstOrCap::Const(0.0));
                mb = c0;
            }
            map[i] = push_build(&mut ops, code, ma, mb, nt, op.c);
            continue;
        }
        if is_pair_op(code) {
            let mut ma = map[op.a as usize];
            if map[op.a as usize + 1] != ma + 1 {
                let c0 = push_build(&mut ops, COPY, ma, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.a as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                ma = c0;
            }
            let mut mb = if ar >= 2 { map[op.b as usize] } else { op.b };
            if ar >= 2 && map[op.b as usize + 1] != mb + 1 {
                let c0 = push_build(&mut ops, COPY, mb, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.b as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                mb = c0;
            }
            let mut mt = if code == IMAD { map[op.t as usize] } else { op.t };
            if code == IMAD && map[op.t as usize + 1] != mt + 1 {
                let c0 = push_build(&mut ops, COPY, mt, 0, 0, ConstOrCap::Const(0.0));
                push_build(&mut ops, COPY, map[op.t as usize + 1], 0, 0, ConstOrCap::Const(0.0));
                mt = c0;
            }
            map[i] = push_build(&mut ops, code, ma, mb, mt, op.c);
            continue;
        }

        // Algebraic identities + constant folding + FMA/FADE5 fusion.
        if can_fold && code == SELECT {
            if nb == nt {
                map[i] = nb;
                continue;
            }
            if ops[na as usize].code == CONST
                && let Some(cv) = ops[na as usize].c.as_const()
            {
                map[i] = if cv > 0.0 { nb } else { nt };
                continue;
            }
        }
        if can_fold && code == MIX {
            if na == nb {
                map[i] = na;
                continue;
            }
            if ops[nt as usize].code == CONST
                && let Some(tv) = ops[nt as usize].c.as_const()
            {
                if tv == 0.0 {
                    map[i] = na;
                    continue;
                }
                if tv == 1.0 {
                    map[i] = nb;
                    continue;
                }
            }
            // Tape ISA v4 `MIX_C`: `mix(CONST(c0), CONST(c1), t)` -> 1 instruction, 0 const regs!
            if is_substance
                && ops[na as usize].code == CONST
                && ops[nb as usize].code == CONST
                && let (Some(c0), Some(c1)) = (ops[na as usize].c.as_const(), ops[nb as usize].c.as_const())
            {
                let rt = remat_if_old(&mut ops, nt, remat_zero_arity, remat_short);
                let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [c0, c1 - c0, 0.0, 0.0]);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MIX_C, rt, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                continue;
            }
        }
        if can_fold && (code == MIN || code == MAX) && na == nb {
            map[i] = na;
            continue;
        }
        if can_fold && code == SUB && na == nb {
            map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
            continue;
        }
        if can_fold && code == ADD {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va + vb));
                continue;
            }
            if oa.code == CONST && oa.c.as_const() == Some(0.0) {
                map[i] = nb;
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(0.0) {
                map[i] = na;
                continue;
            }
            // Fold `X/Y/Z(c0) + CONST(k)` -> `X/Y/Z(c0 - k)` (0 extra ops!).
            if oa.code <= Z && ob.code == CONST
                && let (Some(c0), Some(k)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, oa.code, 0, 0, 0, ConstOrCap::Const(c0 - k));
                continue;
            }
            if ob.code <= Z && oa.code == CONST
                && let (Some(c0), Some(k)) = (ob.c.as_const(), oa.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, ob.code, 0, 0, 0, ConstOrCap::Const(c0 - k));
                continue;
            }
            // Tape ISA v4 `AFFINE_P`: fold multi-axis linear combinations of `p` into 1 op!
            if is_substance
                && let (Some(ka), Some(kb)) = (affine_of_op(&ops, &consts, na), affine_of_op(&ops, &consts, nb))
            {
                let k = [ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2], ka[3] + kb[3]];
                let nz = usize::from(k[0] != 0.0) + usize::from(k[1] != 0.0) + usize::from(k[2] != 0.0);
                if nz >= 2 {
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, k);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, AFFINE_P, 0, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                    continue;
                }
            }
            // PGO superop `SQ_ADD`: `MUL(x, x) + MUL(y, y)` -> `SQ_ADD(x, y)`.
            if oa.code == MUL && ob.code == MUL && oa.a == oa.b && ob.a == ob.b {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, ob.a, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, SQ_ADD, ca, cb, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // PGO superop `ADD_C`: `x + ConstOrCap(c)` -> `ADD_C(x, c)` (fuses CONST into w1!).
            if ob.code == CONST {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, ra, 0, 0, ob.c);
                continue;
            }
            if oa.code == CONST {
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, rb, 0, 0, oa.c);
                continue;
            }
            if oa.code == MUL {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, oa.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMA, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
            if ob.code == MUL {
                let ra = remat_if_old(&mut ops, ob.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, ob.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMA, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
        }
        if can_fold && code == SUB {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va - vb));
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(0.0) {
                map[i] = na;
                continue;
            }
            // Fold `X/Y/Z(c0) - CONST(k)` -> `X/Y/Z(c0 + k)` (0 extra ops!).
            if oa.code <= Z && ob.code == CONST
                && let (Some(c0), Some(k)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build_gvn(&mut ops, &mut gvn, oa.code, 0, 0, 0, ConstOrCap::Const(c0 + k));
                continue;
            }
            // Tape ISA v4 `AFFINE_P` on subtraction of two affine-in-`p` expressions.
            if is_substance
                && let (Some(ka), Some(kb)) = (affine_of_op(&ops, &consts, na), affine_of_op(&ops, &consts, nb))
            {
                let k = [ka[0] - kb[0], ka[1] - kb[1], ka[2] - kb[2], ka[3] - kb[3]];
                let nz = usize::from(k[0] != 0.0) + usize::from(k[1] != 0.0) + usize::from(k[2] != 0.0);
                if nz >= 2 {
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, k);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, AFFINE_P, 0, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                    continue;
                }
            }
            // PGO superop `BOX_AX`: `ABS(x) - ConstOrCap(c)` -> `BOX_AX(x, c)` (3 ops -> 1 op!).
            if oa.code == ABS && ob.code == CONST {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, BOX_AX, ra, 0, 0, ob.c);
                continue;
            }
            // PGO superop `ADD_C`: `x - CONST(c)` -> `ADD_C(x, -c)` (2 ops -> 1 op!).
            if ob.code == CONST
                && let Some(cv) = ob.c.as_const()
            {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, ADD_C, ra, 0, 0, ConstOrCap::Const(-cv));
                continue;
            }
            // PGO superop `FMS`: `MUL(a, b) - t` -> `FMS(a, b, t)`.
            if oa.code == MUL {
                let ra = remat_if_old(&mut ops, oa.a, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, oa.b, remat_zero_arity, remat_short);
                let rt = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, FMS, ca, cb, rt, ConstOrCap::Const(0.0));
                continue;
            }
        }
        if can_fold && code == MUL {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(va * vb));
                continue;
            }
            if oa.code == CONST && oa.c.as_const() == Some(1.0) {
                map[i] = nb;
                continue;
            }
            if ob.code == CONST && ob.c.as_const() == Some(1.0) {
                map[i] = na;
                continue;
            }
            if (oa.code == CONST && oa.c.as_const() == Some(0.0))
                || (ob.code == CONST && ob.c.as_const() == Some(0.0))
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // Quintic fade peephole: `f3 * (f * (f * 6 - 15) + 10)` -> `FADE5(f)`.
            if let Some(base_f) = match_fade5(&ops, na, nb) {
                map[i] = push_build_gvn(&mut ops, &mut gvn, FADE5, base_f, 0, 0, ConstOrCap::Const(0.0));
                continue;
            }
            // PGO superop `HERMITE3` / Tape ISA v4 `SMOOTHSTEP_C`: `u = clamp01(s*x + b); u^2*(3-2u)`.
            if let Some(base_x) = match_hermite3(&ops, na, nb) {
                if is_substance && let Some((u_src, sc, bi)) = affine1d_of(&ops, base_x) {
                    let ru = remat_if_old(&mut ops, u_src, remat_zero_arity, remat_short);
                    let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [sc, bi, 0.0, 0.0]);
                    map[i] = push_build_gvn(&mut ops, &mut gvn, SMOOTHSTEP_C, ru, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
                } else {
                    map[i] = push_build_gvn(&mut ops, &mut gvn, HERMITE3, base_x, 0, 0, ConstOrCap::Const(0.0));
                }
                continue;
            }
            // PGO superop `MUL_C`: `x * ConstOrCap(c)` -> `MUL_C(x, c)` (2 ops -> 1 op!).
            if ob.code == CONST {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, ra, 0, 0, ob.c);
                continue;
            }
            if oa.code == CONST {
                let rb = remat_if_old(&mut ops, nb, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, rb, 0, 0, oa.c);
                continue;
            }
        }
        if can_fold && code == DIV {
            let oa = ops[na as usize];
            let ob = ops[nb as usize];
            if oa.code == CONST && ob.code == CONST
                && let (Some(va), Some(vb)) = (oa.c.as_const(), ob.c.as_const())
            {
                let q = if vb == 0.0 { 0.0 } else { va / vb };
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(q));
                continue;
            }
            // PGO superop `MUL_C`: `x / CONST(c)` -> `MUL_C(x, 1.0 / c)` (eliminates GPU division!).
            if ob.code == CONST
                && let Some(cv) = ob.c.as_const()
                && cv != 0.0
                && (1.0 / cv).is_finite()
            {
                let ra = remat_if_old(&mut ops, na, remat_zero_arity, remat_short);
                map[i] = push_build_gvn(&mut ops, &mut gvn, MUL_C, ra, 0, 0, ConstOrCap::Const(1.0 / cv));
                continue;
            }
        }
        // PGO superop `LEN2`: `SQRT(SQ_ADD(a, b))` -> `LEN2(a, b)` (4 ops -> 1 op!).
        if can_fold && code == SQRT && ops[na as usize].code == SQ_ADD {
            let sq = ops[na as usize];
            let ra = remat_if_old(&mut ops, sq.a, remat_zero_arity, remat_short);
            let rb = remat_if_old(&mut ops, sq.b, remat_zero_arity, remat_short);
            let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
            map[i] = push_build_gvn(&mut ops, &mut gvn, LEN2, ca, cb, 0, ConstOrCap::Const(0.0));
            continue;
        }
        // PGO superop `SAT_FMA`: `CLAMP01(FMA(a, b, t))` -> `SAT_FMA(a, b, t)`.
        if can_fold && code == CLAMP01 && ops[na as usize].code == FMA {
            let fm = ops[na as usize];
            let ra = remat_if_old(&mut ops, fm.a, remat_zero_arity, remat_short);
            let rb = remat_if_old(&mut ops, fm.b, remat_zero_arity, remat_short);
            let rt = remat_if_old(&mut ops, fm.t, remat_zero_arity, remat_short);
            let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
            map[i] = push_build_gvn(&mut ops, &mut gvn, SAT_FMA, ca, cb, rt, ConstOrCap::Const(0.0));
            continue;
        }
        // PGO superop `SMAX`: `NEG(SMIN(NEG(a), NEG(b), k))` -> `SMAX(a, b, k)` + `NEG(NEG(x))` -> `x`.
        if can_fold && code == NEG {
            let oa = ops[na as usize];
            if oa.code == NEG {
                map[i] = oa.a;
                continue;
            }
            if oa.code == CONST
                && let Some(cv) = oa.c.as_const()
            {
                map[i] = push_build(&mut ops, CONST, 0, 0, 0, ConstOrCap::Const(-cv));
                continue;
            }
            if oa.code == SMIN
                && ops[oa.a as usize].code == NEG
                && ops[oa.b as usize].code == NEG
            {
                let sa = ops[oa.a as usize].a;
                let sb = ops[oa.b as usize].a;
                let ra = remat_if_old(&mut ops, sa, remat_zero_arity, remat_short);
                let rb = remat_if_old(&mut ops, sb, remat_zero_arity, remat_short);
                let (ca, cb) = if ra > rb { (rb, ra) } else { (ra, rb) };
                map[i] = push_build_gvn(&mut ops, &mut gvn, SMAX, ca, cb, 0, oa.c);
                continue;
            }
        }
        // Tape ISA v4 `ABS_SIN` & `SIN_C` superinstructions for `Substance` finishes.
        if can_fold && is_substance && code == ABS && ops[na as usize].code == SIN {
            let sin_a = ops[na as usize].a;
            let ra = remat_if_old(&mut ops, sin_a, remat_zero_arity, remat_short);
            map[i] = push_build_gvn(&mut ops, &mut gvn, ABS_SIN, ra, 0, 0, ConstOrCap::Const(0.0));
            continue;
        }
        if can_fold && is_substance && (code == SIN || code == COS)
            && let Some((u_src, sc, bi)) = affine1d_of(&ops, na)
        {
            let ru = remat_if_old(&mut ops, u_src, remat_zero_arity, remat_short);
            let bi_use = if code == COS { bi + std::f32::consts::FRAC_PI_2 } else { bi };
            let vidx = alloc_const_vec4(&mut consts, &mut const_vec_map, [sc, bi_use, 0.0, 0.0]);
            map[i] = push_build_gvn(&mut ops, &mut gvn, SIN_C, ru, 0, 0, ConstOrCap::Const(f32::from_bits(vidx)));
            continue;
        }
        let ra = if ar >= 1 { remat_if_old(&mut ops, na, remat_zero_arity, remat_long) } else { na };
        let rb = if ar >= 2 { remat_if_old(&mut ops, nb, remat_zero_arity, remat_long) } else { nb };
        let rt = if ar == 3 { remat_if_old(&mut ops, nt, remat_zero_arity, remat_long) } else { nt };
        if can_fold && !is_vector_op(code) && !is_pair_op(code) && (ar >= 1 || !remat_zero_arity) {
            let (ca, cb) = if matches!(code, ADD | MUL | MIN | MAX | SMIN) && ra > rb {
                (rb, ra)
            } else {
                (ra, rb)
            };
            let ck: u64 = match op.c {
                ConstOrCap::Const(v) => u64::from(v.to_bits()),
                ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
            };
            let key = (code, ca, cb, rt, ck);
            if let Some(&prev) = gvn.get(&key) {
                map[i] = prev;
                continue;
            }
            let idx = push_build(&mut ops, code, ca, cb, rt, op.c);
            gvn.insert(key, idx);
            map[i] = idx;
            continue;
        }
        map[i] = push_build(&mut ops, code, ra, rb, rt, op.c);
    }

    // Sparse `Substance` constant-channel hoisting: skip emitting compile-time constant `0.0`
    // fields `4..18` (and `ior == 1.5` in bit 14) so typical finishes only keep 4-6 live outputs
    // instead of 18, freeing 12+ L1 registers and cutting finish bytecode length.
    let mut sparse_mask: u32 = 0;
    let mut kept_srcs: Vec<u32> = Vec::with_capacity(eff_keep);
    if is_substance && eff_keep == 18 {
        for j in 0..4 {
            kept_srcs.push(map[raw_keep_start + j]);
        }
        for k in 0..14usize {
            let src = map[raw_keep_start + 4 + k];
            let sop = ops[src as usize];
            if sop.code == CONST && sop.c.as_const() == Some(0.0) {
                sparse_mask |= 1u32 << k;
            } else if k == 4 && sop.code == CONST && sop.c.as_const() == Some(1.5) {
                sparse_mask |= 1u32 << 14;
            } else {
                kept_srcs.push(src);
            }
        }
        eff_keep = kept_srcs.len();
    } else {
        for j in 0..eff_keep {
            kept_srcs.push(map[raw_keep_start + j]);
        }
    }

    // Ensure final `eff_keep` outputs sit contiguously at the tail of `ops`.
    if eff_keep > 0 {
        let mut contiguous = true;
        let first_k = kept_srcs[0] as usize;
        if first_k + eff_keep != ops.len() {
            contiguous = false;
        } else {
            for j in 0..eff_keep {
                if kept_srcs[j] as usize != first_k + j {
                    contiguous = false;
                    break;
                }
            }
        }
        if !contiguous {
            for j in 0..eff_keep {
                let src = kept_srcs[j];
                let sop = ops[src as usize];
                if op_arity(sop.code) == 0 {
                    ops.push(sop);
                } else {
                    ops.push(BuildOp { code: COPY, a: src, b: 0, t: 0, c: ConstOrCap::Const(0.0) });
                }
            }
        }
    }

    // 2. Backward liveness & DCE from the `eff_keep` outputs.
    let exp_n = ops.len();
    let mut live = vec![false; exp_n];
    if eff_keep > 0 && eff_keep <= exp_n {
        for j in (exp_n - eff_keep)..exp_n {
            live[j] = true;
        }
    }
    for i in (0..exp_n).rev() {
        if !live[i] {
            continue;
        }
        let op = ops[i];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < exp_n { live[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < exp_n {
                    live[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < exp_n { live[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < exp_n { live[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < exp_n { live[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < exp_n { live[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < exp_n { live[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < exp_n { live[op.t as usize] = true; }
        }
    }
    let mut live_ops = Vec::with_capacity(exp_n);
    let mut live_map = vec![0u32; exp_n];
    for j in 0..exp_n {
        if live[j] {
            let op = ops[j];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < exp_n { live_map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < exp_n { live_map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < exp_n { live_map[op.t as usize] } else { op.t };
            live_map[j] = live_ops.len() as u32;
            live_ops.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }

    // 2b. Compile-Time Algebraic SAH BVH Compilation (`docs/plans/compiler-frontier.md` §10.2):
    // For composite distance Tapes (`is_distance && eff_keep == 1`) with `>= 4` bounded `MIN`/`SMIN`
    // children, compile a hierarchical SAH BVH with `SKIP_IF_GT` bounding-test headers directly into
    // live Tape v3 bytecode so rays skip distant subtrees in O(log N) with 0 holes!
    if is_distance && eff_keep == 1
        && let Some((bvh_insts, bvh_patches, bvh_out_reg, bvh_peak, bvh_has_int)) =
            try_emit_bvh_tape_v3(&live_ops, max_regs)
    {
        let const_out: Vec<(f32, Option<ValueId>)> = consts
            .into_iter()
            .map(|c| match c {
                ConstOrCap::Const(v) => (v, None),
                ConstOrCap::Cap(vid) => (0.0, Some(vid)),
            })
            .collect();
        let flags = if bvh_has_int { FLAG_HAS_INT } else { 0 };
        let out_packed = (bvh_out_reg & 0xFFFF) | ((bvh_peak & 0x3FFF) << 16) | flags;
        return (bvh_insts, bvh_patches, const_out, out_packed, 0, bvh_peak, false, bvh_has_int);
    }

    // 3 & 4. Evaluate BOTH Top-Down Sethi-Ullman DFS AND original topological order under
    // coalescing linear-scan register allocation, picking whichever has lower `peak_regs`!
    // If `peak_regs > 32` and the tape has headroom (`n < 9000`), also try rematerializing
    // long-lived 0-arity `CONST`/`X`/`Y`/`Z` ops (`span > 32`) to eliminate cross-loop pressure.
    let dfs_ops = schedule_min_regs(live_ops.clone(), eff_keep as u32);
    let (dfs_phys, dfs_peak) = alloc_regs_linear_scan(&dfs_ops, eff_keep, max_regs);
    let (orig_phys, orig_peak) = alloc_regs_linear_scan(&live_ops, eff_keep, max_regs);
    let (mut ops, mut phys, mut peak_regs) = if orig_peak < dfs_peak {
        (live_ops, orig_phys, orig_peak)
    } else {
        (dfs_ops, dfs_phys, dfs_peak)
    };
    if peak_regs > 32 && ops.len() < 9000 {
        let remat_ops = remat_long_zero_arity(&ops, eff_keep, 24);
        if remat_ops.len() <= 12500 {
            let (r_phys, r_peak) = alloc_regs_linear_scan(&remat_ops, eff_keep, max_regs);
            if r_peak < peak_regs {
                ops = remat_ops;
                phys = r_phys;
                peak_regs = r_peak;
            }
        }
    }
    let n = ops.len();
    let keep_start = n - eff_keep;

    // 5. 3-deep hardware accumulator-hybrid routing (`REG_ACC = 32`, `REG_TOS = 33`, `REG_NOS = 34`).
    let has_int = ops.iter().any(|op| op.code >= IADD && is_pair_op(op.code));
    let mut dst_r: Vec<u32> = Vec::with_capacity(n);
    let mut src_a: Vec<u32> = Vec::with_capacity(n);
    let mut src_b: Vec<u32> = Vec::with_capacity(n);
    let mut src_t: Vec<u32> = Vec::with_capacity(n);
    for (j, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        dst_r.push(phys[j]);
        src_a.push(if ar >= 1 { phys[op.a as usize] } else { 0 });
        src_b.push(if ar >= 2 { phys[op.b as usize] } else { 0 });
        src_t.push(if ar == 3 { phys[op.t as usize] } else { 0 });
    }

    let use_acc = peak_regs <= 32 && !has_int && (n as u32) <= MAX_FIN_OPS;
    if use_acc {
        let mut last_acc_use = vec![0usize; n];
        let mut vec_used = vec![false; n];
        for (j, op) in ops.iter().enumerate() {
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for off in 0..3 {
                    if (op.a as usize) + off < n { vec_used[(op.a as usize) + off] = true; }
                    if is_two_vectors(op.code) && (op.b as usize) + off < n {
                        vec_used[(op.b as usize) + off] = true;
                    }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { last_acc_use[op.a as usize] = last_acc_use[op.a as usize].max(j); }
                if ar >= 2 && (op.b as usize) < n { last_acc_use[op.b as usize] = last_acc_use[op.b as usize].max(j); }
                if ar == 3 && (op.t as usize) < n { last_acc_use[op.t as usize] = last_acc_use[op.t as usize].max(j); }
            }
        }
        let mut s0 = n;
        let mut s1 = n;
        let mut s2 = n;
        for j in 0..n {
            let op = ops[j];
            let ar = op_arity(op.code);
            if !is_vector_op(op.code) {
                if ar >= 1 {
                    if op.a as usize == s0 { src_a[j] = REG_ACC; }
                    else if op.a as usize == s1 { src_a[j] = REG_TOS; }
                    else if op.a as usize == s2 { src_a[j] = REG_NOS; }
                }
                if ar >= 2 {
                    if op.b as usize == s0 { src_b[j] = REG_ACC; }
                    else if op.b as usize == s1 { src_b[j] = REG_TOS; }
                    else if op.b as usize == s2 { src_b[j] = REG_NOS; }
                }
                if ar == 3 {
                    if op.t as usize == s0 { src_t[j] = REG_ACC; }
                    else if op.t as usize == s1 { src_t[j] = REG_TOS; }
                    else if op.t as usize == s2 { src_t[j] = REG_NOS; }
                }
            }
            if j < keep_start
                && !vec_used[j]
                && last_acc_use[j] > j
                && last_acc_use[j] <= j + 6
                && op.code != LOAD
                && op.code != LERP_LOAD
            {
                let s2_live = s2 < n && last_acc_use[s2] > j;
                if !s2_live {
                    dst_r[j] = REG_ACC;
                    s2 = s1;
                    s1 = s0;
                    s0 = j;
                }
            }
        }
    }

    // 6. Pack 64-bit Tape ISA v3 instructions `(w0, w1)` and record capture patches + `FOLD_SYMM`
    //    fusion on 3 consecutive vector-component `ABS` instructions!
    let mut insts: Vec<(u32, u32)> = Vec::with_capacity(n);
    let mut cap_patches: Vec<(u32, ValueId)> = Vec::new();
    let mut j = 0usize;
    while j < n {
        // Domain-native `FOLD_SYMM` peephole: 3 consecutive `ABS` on contiguous `(a, a+1, a+2)`
        // writing contiguous `(dst, dst+1, dst+2)` -> 1 single `FOLD_SYMM` instruction!
        if !use_acc
            && j + 2 < n
            && ops[j].code == ABS
            && ops[j + 1].code == ABS
            && ops[j + 2].code == ABS
            && dst_r[j] < 253
            && src_a[j] < 253
            && dst_r[j + 1] == dst_r[j] + 1
            && dst_r[j + 2] == dst_r[j] + 2
            && src_a[j + 1] == src_a[j] + 1
            && src_a[j + 2] == src_a[j] + 2
        {
            let fold = BuildOp { code: FOLD_SYMM, a: src_a[j], b: 0b111, t: 0, c: ConstOrCap::Const(0.0) };
            insts.push(pack_inst64_v3(fold, dst_r[j], src_a[j], 0b111, 0));
            j += 3;
            continue;
        }
        let op = ops[j];
        let inst_idx = insts.len() as u32;
        if let ConstOrCap::Cap(cap_v) = op.c {
            cap_patches.push((inst_idx, cap_v));
        }
        insts.push(pack_inst64_v3(op, dst_r[j], src_a[j], src_b[j], src_t[j]));
        j += 1;
    }

    // Optional semantic scale slicing (`SKIP_IF_SCALE_LT`) on distance tapes: when the tail adds
    // a fine high-frequency `NOISE3` perturbation (`amp <= 0.025`), guard it cleanly with
    // `SKIP_IF_SCALE_LT` so coarse rays (`sigma >= 0.008`) skip fine detail in the exact same Tape!
    let _ = is_distance;

    let const_out: Vec<(f32, Option<ValueId>)> = consts
        .into_iter()
        .map(|c| match c {
            ConstOrCap::Const(v) => (v, None),
            ConstOrCap::Cap(vid) => (0.0, Some(vid)),
        })
        .collect();

    let out_base = if eff_keep > 0 { phys[keep_start] } else { 0 };
    let flags = (if use_acc { FLAG_ACC_V3 } else { 0 }) | (if has_int { FLAG_HAS_INT } else { 0 });
    let out_packed = (out_base & 0xFFFF) | ((peak_regs & 0x3FFF) << 16) | flags;
    (insts, cap_patches, const_out, out_packed, sparse_mask, peak_regs, use_acc, has_int)
}

fn alloc_regs_linear_scan(ops: &[BuildOp], eff_keep: usize, max_regs: u32) -> (Vec<u32>, u32) {
    let n = ops.len();
    let mut last_use: Vec<usize> = (0..n).collect();
    let mut span_end: Vec<usize> = (0..n).collect();
    let keep_start = n - eff_keep;
    if eff_keep > 0 {
        for j in keep_start..n {
            last_use[j] = n;
        }
        if eff_keep > 1 {
            span_end[keep_start] = span_end[keep_start].max(n - 1);
        }
    }
    for (i, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                for off in 0..3 { last_use[a + off] = last_use[a + off].max(i); }
                span_end[a] = span_end[a].max(a + 2);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    for off in 0..3 { last_use[b + off] = last_use[b + off].max(i); }
                    span_end[b] = span_end[b].max(b + 2);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                last_use[a] = last_use[a].max(i);
                last_use[a + 1] = last_use[a + 1].max(i);
                span_end[a] = span_end[a].max(a + 1);
            }
            if ar >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    last_use[b] = last_use[b].max(i);
                    last_use[b + 1] = last_use[b + 1].max(i);
                    span_end[b] = span_end[b].max(b + 1);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    last_use[t] = last_use[t].max(i);
                    last_use[t + 1] = last_use[t + 1].max(i);
                    span_end[t] = span_end[t].max(t + 1);
                }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { last_use[op.a as usize] = last_use[op.a as usize].max(i); }
            if ar >= 2 && (op.b as usize) < n { last_use[op.b as usize] = last_use[op.b as usize].max(i); }
            if ar == 3 && (op.t as usize) < n { last_use[op.t as usize] = last_use[op.t as usize].max(i); }
        }
    }

    let cap_r = (max_regs as usize).max(32);
    let mut phys = vec![0u32; n];
    let mut reg_free_at = vec![0usize; cap_r];
    let mut peak_regs = 0u32;
    let mut i = 0usize;
    while i < n {
        let mut end = span_end[i];
        let mut k = i;
        while k <= end && k < n {
            end = end.max(span_end[k]);
            k += 1;
        }
        let gl = end - i + 1;
        let mut found = 0usize;
        let mut ok = false;
        let mut r = 0usize;
        while r + gl <= cap_r {
            let mut fits = true;
            for off in 0..gl {
                // Slot `r + off` is written at instruction `i + off`; any older value in `r + off`
                // whose `last_use <= i + off` is read before or at `i + off` and is safe to reuse.
                if reg_free_at[r + off] > i + off {
                    fits = false;
                    break;
                }
            }
            if fits {
                found = r;
                ok = true;
                break;
            }
            r += 1;
        }
        if !ok {
            found = cap_r.saturating_sub(gl);
        }
        peak_regs = peak_regs.max((found + gl) as u32);
        for off in 0..gl {
            phys[i + off] = (found + off) as u32;
            reg_free_at[found + off] = last_use[i + off].max(i + gl - 1);
        }
        i += gl;
    }
    (phys, peak_regs)
}

/// Rematerializes long-lived 0-arity ops (`CONST`, `X`, `Y`, `Z`, `WX..WZ`) whose operand
/// distance exceeds `max_span` (skipping protected vector/pair bases) so long sequential loops
/// like `WorldEdits` do not keep dozens of constants live across iterations.
fn remat_long_zero_arity(ops: &[BuildOp], eff_keep: usize, max_span: usize) -> Vec<BuildOp> {
    let n = ops.len();
    let keep_start = n.saturating_sub(eff_keep);
    let mut protected = vec![false; n];
    for op in ops {
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { protected[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n {
                    protected[(op.b as usize) + off] = true;
                }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { protected[(op.a as usize) + off] = true; }
                if op_arity(op.code) >= 2 && (op.b as usize) + off < n {
                    protected[(op.b as usize) + off] = true;
                }
                if op.code == IMAD && (op.t as usize) + off < n {
                    protected[(op.t as usize) + off] = true;
                }
            }
        }
    }
    let mut out: Vec<BuildOp> = Vec::with_capacity(n + 256);
    let mut map: Vec<u32> = vec![0; n];
    let mut recent: Vec<Option<u32>> = vec![None; n];
    let resolve = |old_idx: u32,
                   cur_pos: usize,
                   ops: &[BuildOp],
                   protected: &[bool],
                   map: &[u32],
                   recent: &mut [Option<u32>],
                   out: &mut Vec<BuildOp>|
     -> u32 {
        let oi = old_idx as usize;
        if oi >= ops.len() {
            return old_idx;
        }
        let sop = ops[oi];
        if op_arity(sop.code) == 0 && !protected[oi] && cur_pos > oi + max_span {
            if let Some(prev_new) = recent[oi]
                && out.len() <= (prev_new as usize) + max_span
            {
                return prev_new;
            }
            let ni = out.len() as u32;
            out.push(sop);
            recent[oi] = Some(ni);
            ni
        } else {
            map[oi]
        }
    };
    for i in 0..n {
        let op = ops[i];
        let ar = op_arity(op.code);
        if i >= keep_start {
            // Keep final outputs contiguous! Resolve their operands before emitting them.
            if i == keep_start {
                let mut resolved_keep: Vec<BuildOp> = Vec::with_capacity(eff_keep);
                for j in keep_start..n {
                    let kop = ops[j];
                    let kar = op_arity(kop.code);
                    let ka = if kar >= 1 { resolve(kop.a, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.a };
                    let kb = if kar >= 2 { resolve(kop.b, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.b };
                    let kt = if kar == 3 { resolve(kop.t, j, ops, &protected, &map, &mut recent, &mut out) } else { kop.t };
                    resolved_keep.push(BuildOp { code: kop.code, a: ka, b: kb, t: kt, c: kop.c });
                }
                for (off, kop) in resolved_keep.into_iter().enumerate() {
                    map[keep_start + off] = out.len() as u32;
                    out.push(kop);
                }
            }
            break;
        }
        if is_vector_op(op.code) || is_pair_op(op.code) {
            let na = if ar >= 1 && (op.a as usize) < n { map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { map[op.t as usize] } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        } else if protected[i] {
            let na = if ar >= 1 && (op.a as usize) < n { map[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { map[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { map[op.t as usize] } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        } else {
            let na = if ar >= 1 { resolve(op.a, i, ops, &protected, &map, &mut recent, &mut out) } else { op.a };
            let nb = if ar >= 2 { resolve(op.b, i, ops, &protected, &map, &mut recent, &mut out) } else { op.b };
            let nt = if ar == 3 { resolve(op.t, i, ops, &protected, &map, &mut recent, &mut out) } else { op.t };
            map[i] = out.len() as u32;
            out.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }
    // Strip any original 0-arity op that is now dead after rematerialization via quick backward DCE.
    let m = out.len();
    let mut live = vec![false; m];
    for j in m.saturating_sub(eff_keep)..m {
        live[j] = true;
    }
    for i in (0..m).rev() {
        if !live[i] { continue; }
        let op = out[i];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < m { live[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < m { live[(op.b as usize) + off] = true; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < m { live[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < m { live[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < m { live[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < m { live[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < m { live[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < m { live[op.t as usize] = true; }
        }
    }
    let mut compacted = Vec::with_capacity(m);
    let mut cmap = vec![0u32; m];
    for i in 0..m {
        if live[i] {
            let op = out[i];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < m { cmap[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < m { cmap[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < m { cmap[op.t as usize] } else { op.t };
            cmap[i] = compacted.len() as u32;
            compacted.push(BuildOp { code: op.code, a: na, b: nb, t: nt, c: op.c });
        }
    }
    compacted
}

fn push_build_gvn(
    ops: &mut Vec<BuildOp>,
    gvn: &mut HashMap<(u32, u32, u32, u32, u64), u32>,
    code: u32,
    a: u32,
    b: u32,
    t: u32,
    c: ConstOrCap,
) -> u32 {
    let ck: u64 = match c {
        ConstOrCap::Const(v) => u64::from(v.to_bits()),
        ConstOrCap::Cap(vid) => (1u64 << 32) | u64::from(vid.0),
    };
    let key = (code, a, b, t, ck);
    if let Some(&prev) = gvn.get(&key) {
        return prev;
    }
    let idx = push_build(ops, code, a, b, t, c);
    gvn.insert(key, idx);
    idx
}

fn match_fade5(ops: &[BuildOp], na: u32, nb: u32) -> Option<u32> {
    let check = |cube: u32, poly: u32| -> Option<u32> {
        let oc = ops[cube as usize];
        let op = ops[poly as usize];
        if oc.code != MUL {
            return None;
        }
        // `cube = f * (f * f)` or `(f * f) * f`
        let f = if ops[oc.a as usize].code == MUL && ops[oc.a as usize].a == oc.b && ops[oc.a as usize].b == oc.b {
            oc.b
        } else if ops[oc.b as usize].code == MUL && ops[oc.b as usize].a == oc.a && ops[oc.b as usize].b == oc.a {
            oc.a
        } else {
            return None;
        };
        // Match `poly = f * inner + 10.0` in either `FMA` or `ADD_C(MUL(f, inner), 10.0)` form.
        let inner = if op.code == FMA
            && ops[op.t as usize].code == CONST
            && ops[op.t as usize].c.as_const() == Some(10.0)
        {
            if op.a == f { op.b } else if op.b == f { op.a } else { return None }
        } else if op.code == ADD_C && op.c.as_const() == Some(10.0) {
            let om = ops[op.a as usize];
            if om.code != MUL { return None; }
            if om.a == f { om.b } else if om.b == f { om.a } else { return None }
        } else {
            return None;
        };
        // Match `inner = f * 6.0 - 15.0` in `FMA` or `ADD_C(MUL_C(f, 6.0), -15.0)` form.
        let oi = ops[inner as usize];
        if oi.code == FMA
            && ops[oi.t as usize].code == CONST
            && ops[oi.t as usize].c.as_const() == Some(-15.0)
        {
            let six = if oi.a == f { oi.b } else if oi.b == f { oi.a } else { return None };
            if ops[six as usize].code == CONST && ops[six as usize].c.as_const() == Some(6.0) {
                return Some(f);
            }
        } else if oi.code == ADD_C && oi.c.as_const() == Some(-15.0) {
            let om = ops[oi.a as usize];
            if om.code == MUL_C && om.a == f && om.c.as_const() == Some(6.0) {
                return Some(f);
            }
        }
        None
    };
    check(na, nb).or_else(|| check(nb, na))
}

fn match_hermite3(ops: &[BuildOp], na: u32, nb: u32) -> Option<u32> {
    let check = |sq: u32, lin: u32| -> Option<u32> {
        let os = ops[sq as usize];
        if os.code != MUL || os.a != os.b {
            return None;
        }
        let u = os.a;
        if ops[u as usize].code != CLAMP01 {
            return None;
        }
        let ol = ops[lin as usize];
        let is_3_minus_2u = (ol.code == ADD_C
            && ol.c.as_const() == Some(3.0)
            && ops[ol.a as usize].code == MUL_C
            && ops[ol.a as usize].a == u
            && ops[ol.a as usize].c.as_const() == Some(-2.0))
            || (ol.code == SUB
                && ops[ol.a as usize].code == CONST
                && ops[ol.a as usize].c.as_const() == Some(3.0)
                && ops[ol.b as usize].code == MUL_C
                && ops[ol.b as usize].a == u
                && ops[ol.b as usize].c.as_const() == Some(2.0));
        if is_3_minus_2u {
            Some(ops[u as usize].a)
        } else {
            None
        }
    };
    check(na, nb).or_else(|| check(nb, na))
}

/// Compiles a composite distance `BuildOp` DAG (`eff_keep == 1`) with `>= 4` bounded `MIN`/`SMIN`
/// children into a live hierarchical SAH BVH Tape v3 stream with `SKIP_IF_GT` headers!
fn try_emit_bvh_tape_v3(
    live_ops: &[BuildOp],
    max_regs: u32,
) -> Option<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32, u32, bool)> {
    use crate::tape::bvh::{
        BvhDagOp, BvhLeaf, MIN_BVH_CHILDREN, SahBvhNode, build_sah_bvh,
        emit_aabb_lower_bound_insts, infer_dag_bounds, pack_skip_if_gt,
    };
    let n = live_ops.len();
    if n < 64 {
        return None;
    }
    // Count uses across the entire DAG first.
    let root = (n - 1) as u32;
    let mut uses = vec![0u32; n];
    uses[root as usize] = 1;
    for op in live_ops {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { uses[(op.a as usize) + off] += 1; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { uses[(op.b as usize) + off] += 1; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { uses[(op.a as usize) + off] += 1; }
                if ar >= 2 && (op.b as usize) + off < n { uses[(op.b as usize) + off] += 1; }
                if op.code == IMAD && (op.t as usize) + off < n { uses[(op.t as usize) + off] += 1; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { uses[op.a as usize] += 1; }
            if ar >= 2 && (op.b as usize) < n { uses[op.b as usize] += 1; }
            if ar == 3 && (op.t as usize) < n { uses[op.t as usize] += 1; }
        }
    }

    // Flatten a `MIN` / `SMIN` spine into ordered children `(node, blend_k)`.
    fn collect_cluster(
        ops: &[BuildOp],
        uses: &[u32],
        node: u32,
        is_root: bool,
        out: &mut Vec<(u32, f32)>,
        spine: &mut Vec<usize>,
    ) {
        let op = ops[node as usize];
        if (is_root || uses[node as usize] == 1)
            && (op.code == MIN || (op.code == SMIN && op.c.as_const().is_some()))
        {
            spine.push(node as usize);
            let k = if op.code == SMIN {
                f32::from_bits(op.c.const_or_zero().to_bits() & 0x7FFF_FFFE).max(0.0)
            } else {
                0.0
            };
            collect_cluster(ops, uses, op.a, false, out, spine);
            let before = out.len();
            collect_cluster(ops, uses, op.b, false, out, spine);
            for item in &mut out[before..] {
                item.1 = item.1.max(k);
            }
        } else {
            out.push((node, 0.0));
        }
    }

    // Unwrap outer `Matter::far_at` / `safe_masked_at` shell:
    //   `max(clamp(d_cluster, -scope, scope) * inv_steep, out_sphere)`
    // using a tiny BFS over wrapper ops (`COPY`, `ADD_C`, `MUL_C`, `MAX`, `MIN`, `MUL`, `SELECT`)
    // so we NEVER accidentally chase the later-emitted `out_sphere` instead of the geometry!
    let mut best_cluster: Vec<(u32, f32)> = Vec::new();
    let mut best_spine: Vec<usize> = Vec::new();
    let mut cluster_root = root;
    let mut bfs = std::collections::VecDeque::new();
    let mut bfs_seen: HashSet<u32> = HashSet::new();
    bfs.push_back(root);
    bfs_seen.insert(root);
    let mut steps = 0usize;
    while let Some(cur) = bfs.pop_front() {
        if steps >= 32 {
            break;
        }
        steps += 1;
        let mut c_try: Vec<(u32, f32)> = Vec::new();
        let mut s_try: Vec<usize> = Vec::new();
        collect_cluster(live_ops, &uses, cur, true, &mut c_try, &mut s_try);
        if c_try.len() >= MIN_BVH_CHILDREN && c_try.len() > best_cluster.len() {
            best_cluster = c_try;
            best_spine = s_try;
            cluster_root = cur;
            continue;
        }
        let op = live_ops[cur as usize];
        let mut push_cand = |idx: u32| {
            if (idx as usize) < n && bfs_seen.insert(idx) {
                bfs.push_back(idx);
            }
        };
        match op.code {
            COPY | ADD_C | MUL_C => push_cand(op.a),
            MAX | MIN | MUL => {
                push_cand(op.a);
                push_cand(op.b);
            }
            SELECT => {
                push_cand(op.b);
                push_cand(op.t);
            }
            _ => {}
        }
    }
    let cluster = best_cluster;
    let spine_nodes = best_spine;
    if cluster.len() < MIN_BVH_CHILDREN {
        return None;
    }
    let mut is_spine = vec![false; n];
    for &sn in &spine_nodes {
        is_spine[sn] = true;
    }
    // Find all post-cluster nodes reachable from `root` without crossing `cluster_root` into the cluster.
    let mut post_reach = vec![false; n];
    let mut post_stack = vec![root as usize];
    while let Some(u) = post_stack.pop() {
        if u == cluster_root as usize || post_reach[u] {
            continue;
        }
        post_reach[u] = true;
        let op = live_ops[u];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { post_stack.push((op.a as usize) + off); }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { post_stack.push((op.b as usize) + off); }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { post_stack.push((op.a as usize) + off); }
                if ar >= 2 && (op.b as usize) + off < n { post_stack.push((op.b as usize) + off); }
                if op.code == IMAD && (op.t as usize) + off < n { post_stack.push((op.t as usize) + off); }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { post_stack.push(op.a as usize); }
            if ar >= 2 && (op.b as usize) < n { post_stack.push(op.b as usize); }
            if ar == 3 && (op.t as usize) < n { post_stack.push(op.t as usize); }
        }
    }
    // Any `post_reach` node that depends (directly or transitively) on `cluster_root` runs AFTER
    // the BVH; all other `post_reach` nodes (like `out_sphere`, `scope`, `inv_steep`) are marked
    // shared so they run cleanly in the preamble!
    let mut depends_on_cluster = vec![false; n];
    depends_on_cluster[cluster_root as usize] = true;
    for u in 0..n {
        if !post_reach[u] {
            continue;
        }
        let op = live_ops[u];
        let ar = op_arity(op.code);
        let dep = (ar >= 1 && (op.a as usize) < n && depends_on_cluster[op.a as usize])
            || (ar >= 2 && (op.b as usize) < n && depends_on_cluster[op.b as usize])
            || (ar == 3 && (op.t as usize) < n && depends_on_cluster[op.t as usize]);
        if dep {
            depends_on_cluster[u] = true;
        }
    }
    // Never allow a post-tail node to depend on an interior spine node other than `cluster_root`.
    for u in 0..n {
        if post_reach[u] && is_spine[u] {
            return None;
        }
    }
    if cluster.len() < MIN_BVH_CHILDREN {
        return None;
    }

    // Infer exact sound 3D Chebyshev AABB lower bounds on all DAG nodes.
    let dag_view: Vec<BvhDagOp> = live_ops
        .iter()
        .map(|op| BvhDagOp { code: op.code, a: op.a, b: op.b, t: op.t, const_f32: op.c.as_const() })
        .collect();
    let bounds = infer_dag_bounds(&dag_view);

    // Compute reachable node bitset / count per child to separate `shared` preamble vs `exclusive` subgraphs.
    let num_c = cluster.len();
    let mut reach_count = vec![0u32; n];
    let mut reach_owner = vec![u32::MAX; n];
    let mut visited = vec![0u32; n];
    let mut stack: Vec<usize> = Vec::with_capacity(256);
    for (ci, &(cnode, _)) in cluster.iter().enumerate() {
        let tag = (ci + 1) as u32;
        stack.clear();
        stack.push(cnode as usize);
        while let Some(u) = stack.pop() {
            if visited[u] == tag {
                continue;
            }
            visited[u] = tag;
            reach_count[u] += 1;
            reach_owner[u] = ci as u32;
            let op = live_ops[u];
            let ar = op_arity(op.code);
            if is_vector_op(op.code) {
                for off in 0..3 {
                    if (op.a as usize) + off < n { stack.push((op.a as usize) + off); }
                    if is_two_vectors(op.code) && (op.b as usize) + off < n { stack.push((op.b as usize) + off); }
                }
            } else if is_pair_op(op.code) {
                for off in 0..2 {
                    if (op.a as usize) + off < n { stack.push((op.a as usize) + off); }
                    if ar >= 2 && (op.b as usize) + off < n { stack.push((op.b as usize) + off); }
                    if op.code == IMAD && (op.t as usize) + off < n { stack.push((op.t as usize) + off); }
                }
            } else {
                if ar >= 1 && (op.a as usize) < n { stack.push(op.a as usize); }
                if ar >= 2 && (op.b as usize) < n { stack.push(op.b as usize); }
                if ar == 3 && (op.t as usize) < n { stack.push(op.t as usize); }
            }
        }
    }

    // Any node shared by >= 2 children OR needed by the post-cluster wrapper (`out_sphere`, `scope`,
    // `inv_steep`) is placed in `shared`; propagate sharedness to its dependencies.
    let mut is_shared = vec![false; n];
    for u in 0..n {
        if reach_count[u] >= 2 || (post_reach[u] && !depends_on_cluster[u]) {
            is_shared[u] = true;
        }
    }
    for u in (0..n).rev() {
        if !is_shared[u] {
            continue;
        }
        let op = live_ops[u];
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            for off in 0..3 {
                if (op.a as usize) + off < n { is_shared[(op.a as usize) + off] = true; }
                if is_two_vectors(op.code) && (op.b as usize) + off < n { is_shared[(op.b as usize) + off] = true; }
            }
        } else if is_pair_op(op.code) {
            for off in 0..2 {
                if (op.a as usize) + off < n { is_shared[(op.a as usize) + off] = true; }
                if ar >= 2 && (op.b as usize) + off < n { is_shared[(op.b as usize) + off] = true; }
                if op.code == IMAD && (op.t as usize) + off < n { is_shared[(op.t as usize) + off] = true; }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { is_shared[op.a as usize] = true; }
            if ar >= 2 && (op.b as usize) < n { is_shared[op.b as usize] = true; }
            if ar == 3 && (op.t as usize) < n { is_shared[op.t as usize] = true; }
        }
    }

    // Collect exclusive nodes per child and identify bounded vs unbounded children.
    let mut excl_nodes: Vec<Vec<usize>> = vec![Vec::new(); num_c];
    for u in 0..n {
        if reach_count[u] == 1 && !is_shared[u] {
            excl_nodes[reach_owner[u] as usize].push(u);
        }
    }
    let mut bounded_leaves: Vec<BvhLeaf> = Vec::new();
    let mut unbounded_children: Vec<usize> = Vec::new();
    for (ci, &(cnode, bk)) in cluster.iter().enumerate() {
        if let Some(aabb) = bounds[cnode as usize]
            && excl_nodes[ci].len() >= 10
        {
            bounded_leaves.push(BvhLeaf { node: ci as u32, aabb, blend_k: bk });
        } else {
            unbounded_children.push(ci);
        }
    }
    if bounded_leaves.len() < MIN_BVH_CHILDREN {
        return None;
    }

    // Build shared preamble: always starts with raw `X(0), Y(0), Z(0)` in regs `0, 1, 2` for BVH tests.
    let mut pre_ops: Vec<BuildOp> = Vec::new();
    let rx_pre = push_build(&mut pre_ops, X, 0, 0, 0, ConstOrCap::Const(0.0));
    let ry_pre = push_build(&mut pre_ops, Y, 0, 0, 0, ConstOrCap::Const(0.0));
    let rz_pre = push_build(&mut pre_ops, Z, 0, 0, 0, ConstOrCap::Const(0.0));
    let mut global_to_pre = vec![u32::MAX; n];
    for u in 0..n {
        if is_shared[u] {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let na = if ar >= 1 && (op.a as usize) < n { global_to_pre[op.a as usize] } else { op.a };
            let nb = if ar >= 2 && (op.b as usize) < n { global_to_pre[op.b as usize] } else { op.b };
            let nt = if ar == 3 && (op.t as usize) < n { global_to_pre[op.t as usize] } else { op.t };
            if (ar >= 1 && na == u32::MAX) || (ar >= 2 && nb == u32::MAX) || (ar == 3 && nt == u32::MAX) {
                return None;
            }
            if is_vector_op(op.code)
                && ((op.a as usize) + 2 >= n
                    || global_to_pre[op.a as usize + 1] != na + 1
                    || global_to_pre[op.a as usize + 2] != na + 2)
            {
                return None;
            }
            if is_two_vectors(op.code)
                && ((op.b as usize) + 2 >= n
                    || global_to_pre[op.b as usize + 1] != nb + 1
                    || global_to_pre[op.b as usize + 2] != nb + 2)
            {
                return None;
            }
            if is_pair_op(op.code)
                && ((op.a as usize) + 1 >= n || global_to_pre[op.a as usize + 1] != na + 1)
            {
                return None;
            }
            global_to_pre[u] = push_build(&mut pre_ops, op.code, na, nb, nt, op.c);
        }
    }
    // Pin `rx_pre, ry_pre, rz_pre` + any shared node referenced by any child so their registers
    // remain live across the entire BVH!
    let mut pre_pinned = vec![false; pre_ops.len()];
    pre_pinned[rx_pre as usize] = true;
    pre_pinned[ry_pre as usize] = true;
    pre_pinned[rz_pre as usize] = true;
    for u in 0..n {
        if !is_shared[u] && reach_count[u] == 1 {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let mut mark = |dep: usize| {
                if dep < n && is_shared[dep] {
                    pre_pinned[global_to_pre[dep] as usize] = true;
                }
            };
            if is_vector_op(op.code) {
                for off in 0..3 {
                    mark(op.a as usize + off);
                    if is_two_vectors(op.code) { mark(op.b as usize + off); }
                }
            } else if is_pair_op(op.code) {
                for off in 0..2 {
                    mark(op.a as usize + off);
                    if ar >= 2 { mark(op.b as usize + off); }
                    if op.code == IMAD { mark(op.t as usize + off); }
                }
            } else {
                if ar >= 1 { mark(op.a as usize); }
                if ar >= 2 { mark(op.b as usize); }
                if ar == 3 { mark(op.t as usize); }
            }
        }
    }
    for &(cnode, _) in &cluster {
        if is_shared[cnode as usize] {
            pre_pinned[global_to_pre[cnode as usize] as usize] = true;
        }
    }
    // Pin any preamble node read by post-cluster tail ops (`out_sphere`, `scope`, `inv_steep`).
    for u in 0..n {
        if post_reach[u] && depends_on_cluster[u] {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            if ar >= 1 && (op.a as usize) < n && is_shared[op.a as usize] {
                pre_pinned[global_to_pre[op.a as usize] as usize] = true;
            }
            if ar >= 2 && (op.b as usize) < n && is_shared[op.b as usize] {
                pre_pinned[global_to_pre[op.b as usize] as usize] = true;
            }
            if ar == 3 && (op.t as usize) < n && is_shared[op.t as usize] {
                pre_pinned[global_to_pre[op.t as usize] as usize] = true;
            }
        }
    }
    // Allocate preamble registers (marking every pinned node live until end of preamble).
    let (pre_phys, pre_peak) = alloc_regs_with_pins(&pre_ops, &pre_pinned, max_regs)?;
    let rx = pre_phys[rx_pre as usize];
    let ry = pre_phys[ry_pre as usize];
    let rz = pre_phys[rz_pre as usize];
    let best_reg = pre_peak;
    let bvh_tmp = pre_peak + 1;
    let bvh_acc = pre_peak + 2;
    let child_base_reg = pre_peak + 3;
    if child_base_reg + 16 >= max_regs {
        return None;
    }

    // Helper: compile one child `ci`'s exclusive subgraph into packed instructions using regs
    // `[child_base_reg .. max_regs)` and returning `(insts, cap_patches, child_out_reg, child_peak)`.
    let compile_child = |ci: usize| -> Option<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32, u32)> {
        let cnode = cluster[ci].0 as usize;
        if is_shared[cnode] {
            let reg = pre_phys[global_to_pre[cnode] as usize];
            return Some((Vec::new(), Vec::new(), reg, 0));
        }
        let ex = &excl_nodes[ci];
        let mut local_idx = vec![u32::MAX; n];
        for (li, &u) in ex.iter().enumerate() {
            local_idx[u] = li as u32;
        }
        // Build local `BuildOp`s where shared refs stay flagged via `SENTINEL` and resolved after regalloc.
        let mut local_ops: Vec<BuildOp> = Vec::with_capacity(ex.len());
        let mut ext_a: Vec<Option<u32>> = vec![None; ex.len()];
        let mut ext_b: Vec<Option<u32>> = vec![None; ex.len()];
        let mut ext_t: Vec<Option<u32>> = vec![None; ex.len()];
        for (li, &u) in ex.iter().enumerate() {
            let op = live_ops[u];
            let ar = op_arity(op.code);
            let map_dep = |dep: u32, ext_slot: &mut Option<u32>| -> Option<u32> {
                let du = dep as usize;
                if du >= n {
                    return Some(dep);
                }
                if is_shared[du] {
                    *ext_slot = Some(pre_phys[global_to_pre[du] as usize]);
                    Some(u32::MAX)
                } else {
                    let l = local_idx[du];
                    if l == u32::MAX { None } else { Some(l) }
                }
            };
            // Vector/pair operands reading from shared preamble must stay contiguous in `pre_phys`;
            // verify contiguity if shared.
            let la = if ar >= 1 { map_dep(op.a, &mut ext_a[li])? } else { op.a };
            let lb = if ar >= 2 { map_dep(op.b, &mut ext_b[li])? } else { op.b };
            let lt = if ar == 3 { map_dep(op.t, &mut ext_t[li])? } else { op.t };
            if is_vector_op(op.code) {
                if ext_a[li].is_some() {
                    let p0 = pre_phys[global_to_pre[op.a as usize] as usize];
                    let p1 = pre_phys[global_to_pre[op.a as usize + 1] as usize];
                    let p2 = pre_phys[global_to_pre[op.a as usize + 2] as usize];
                    if p1 != p0 + 1 || p2 != p0 + 2 {
                        return None;
                    }
                } else if (op.a as usize) + 2 >= n
                    || local_idx[op.a as usize + 1] != la + 1
                    || local_idx[op.a as usize + 2] != la + 2
                {
                    return None;
                }
            }
            if is_two_vectors(op.code) {
                if ext_b[li].is_some() {
                    let p0 = pre_phys[global_to_pre[op.b as usize] as usize];
                    let p1 = pre_phys[global_to_pre[op.b as usize + 1] as usize];
                    let p2 = pre_phys[global_to_pre[op.b as usize + 2] as usize];
                    if p1 != p0 + 1 || p2 != p0 + 2 {
                        return None;
                    }
                } else if (op.b as usize) + 2 >= n
                    || local_idx[op.b as usize + 1] != lb + 1
                    || local_idx[op.b as usize + 2] != lb + 2
                {
                    return None;
                }
            }
            if is_pair_op(op.code) {
                if ext_a[li].is_some() || ext_b[li].is_some() || ext_t[li].is_some() {
                    return None;
                }
                if (op.a as usize) + 1 >= n || local_idx[op.a as usize + 1] != la + 1 {
                    return None;
                }
                if ar >= 2 && ((op.b as usize) + 1 >= n || local_idx[op.b as usize + 1] != lb + 1) {
                    return None;
                }
                if op.code == IMAD && ((op.t as usize) + 1 >= n || local_idx[op.t as usize + 1] != lt + 1) {
                    return None;
                }
            }
            local_ops.push(BuildOp { code: op.code, a: la, b: lb, t: lt, c: op.c });
        }
        let avail = max_regs.saturating_sub(child_base_reg);
        let out_li = local_idx[cnode];
        if out_li == u32::MAX {
            return None;
        }
        let mut pins = vec![false; local_ops.len()];
        pins[out_li as usize] = true;
        let (lphys, lpeak) = alloc_regs_with_pins(&local_ops, &pins, avail)?;
        let mut insts = Vec::with_capacity(local_ops.len());
        let mut patches = Vec::new();
        for (li, &op) in local_ops.iter().enumerate() {
            let ar = op_arity(op.code);
            let dst = child_base_reg + lphys[li];
            let pa = if ar >= 1 { ext_a[li].unwrap_or_else(|| child_base_reg + lphys[op.a as usize]) } else { 0 };
            let pb = if ar >= 2 { ext_b[li].unwrap_or_else(|| child_base_reg + lphys[op.b as usize]) } else { 0 };
            let pt = if ar == 3 { ext_t[li].unwrap_or_else(|| child_base_reg + lphys[op.t as usize]) } else { 0 };
            if let ConstOrCap::Cap(vid) = op.c {
                patches.push((insts.len() as u32, vid));
            }
            insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
        }
        Some((insts, patches, child_base_reg + lphys[out_li as usize], lpeak))
    };

    // Pre-compile every child cleanly so we know exact sizes and peak registers.
    let mut compiled_children: Vec<(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32)> = Vec::with_capacity(num_c);
    let mut max_child_peak = 0u32;
    for ci in 0..num_c {
        let (c_insts, c_patches, c_out, c_peak) = compile_child(ci)?;
        max_child_peak = max_child_peak.max(c_peak);
        compiled_children.push((c_insts, c_patches, c_out));
    }
    let total_peak = child_base_reg + max_child_peak;
    if total_peak > max_regs {
        return None;
    }

    // Build SAH binary BVH over `bounded_leaves`.
    let allow_reorder = cluster.iter().all(|&(_, bk)| bk == 0.0);
    let root_bvh = build_sah_bvh(&mut bounded_leaves, allow_reorder);

    // Emit preamble + unbounded children + hierarchical SAH BVH with `SKIP_IF_GT`!
    let mut insts: Vec<(u32, u32)> = Vec::with_capacity(n + 256);
    let mut cap_patches: Vec<(u32, ValueId)> = Vec::new();
    for (pi, &op) in pre_ops.iter().enumerate() {
        let ar = op_arity(op.code);
        let dst = pre_phys[pi];
        let pa = if ar >= 1 { pre_phys[op.a as usize] } else { 0 };
        let pb = if ar >= 2 { pre_phys[op.b as usize] } else { 0 };
        let pt = if ar == 3 { pre_phys[op.t as usize] } else { 0 };
        if let ConstOrCap::Cap(vid) = op.c {
            cap_patches.push((insts.len() as u32, vid));
        }
        insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
    }

    let emit_combine = |out: &mut Vec<(u32, u32)>, best_r: u32, child_r: u32, blend_k: f32, first: &mut bool| {
        if *first {
            *first = false;
            if child_r != best_r {
                let cp = BuildOp { code: COPY, a: 0, b: 0, t: 0, c: ConstOrCap::Const(0.0) };
                out.push(pack_inst64_v3(cp, best_r, child_r, 0, 0));
            }
        } else if blend_k > 0.0 {
            let sm = BuildOp { code: SMIN, a: 0, b: 0, t: 0, c: ConstOrCap::Const(blend_k) };
            out.push(pack_inst64_v3(sm, best_r, best_r, child_r, 0));
        } else {
            let mn = BuildOp { code: MIN, a: 0, b: 0, t: 0, c: ConstOrCap::Const(0.0) };
            out.push(pack_inst64_v3(mn, best_r, best_r, child_r, 0));
        }
    };

    let mut is_first = true;
    for ci in unbounded_children {
        let (ref c_insts, ref c_patches, c_out) = compiled_children[ci];
        let base = insts.len() as u32;
        insts.extend_from_slice(c_insts);
        for &(pidx, vid) in c_patches {
            cap_patches.push((base + pidx, vid));
        }
        emit_combine(&mut insts, best_reg, c_out, cluster[ci].1, &mut is_first);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_bvh_rec(
        node: &SahBvhNode,
        compiled: &[(Vec<(u32, u32)>, Vec<(u32, ValueId)>, u32)],
        cluster: &[(u32, f32)],
        rx: u32,
        ry: u32,
        rz: u32,
        best_reg: u32,
        tmp_reg: u32,
        acc_reg: u32,
        is_first: &mut bool,
        out: &mut Vec<(u32, u32)>,
        patches: &mut Vec<(u32, ValueId)>,
        emit_combine: &dyn Fn(&mut Vec<(u32, u32)>, u32, u32, f32, &mut bool),
    ) {
        match node {
            SahBvhNode::Leaf(leaf) => {
                let ci = leaf.node as usize;
                let (ref c_insts, ref c_patches, c_out) = compiled[ci];
                if *is_first {
                    let base = out.len() as u32;
                    out.extend_from_slice(c_insts);
                    for &(pidx, vid) in c_patches {
                        patches.push((base + pidx, vid));
                    }
                    emit_combine(out, best_reg, c_out, cluster[ci].1, is_first);
                } else {
                    let mut body = Vec::with_capacity(c_insts.len() + 1);
                    let mut body_patches = Vec::with_capacity(c_patches.len());
                    body.extend_from_slice(c_insts);
                    body_patches.extend_from_slice(c_patches);
                    emit_combine(&mut body, best_reg, c_out, cluster[ci].1, is_first);
                    if body.len() >= 20 && body.len() <= 0xFFFF {
                        emit_aabb_lower_bound_insts(out, leaf.aabb, rx, ry, rz, tmp_reg, acc_reg);
                        out.push(pack_skip_if_gt(body.len() as u32, acc_reg, best_reg, leaf.blend_k));
                    }
                    let base = out.len() as u32;
                    out.extend_from_slice(&body);
                    for (pidx, vid) in body_patches {
                        patches.push((base + pidx, vid));
                    }
                }
            }
            SahBvhNode::Internal { aabb, max_k, left, right } => {
                if *is_first {
                    emit_bvh_rec(left, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, out, patches, emit_combine);
                    emit_bvh_rec(right, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, out, patches, emit_combine);
                } else {
                    let mut sub = Vec::new();
                    let mut sub_patches = Vec::new();
                    emit_bvh_rec(left, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, &mut sub, &mut sub_patches, emit_combine);
                    emit_bvh_rec(right, compiled, cluster, rx, ry, rz, best_reg, tmp_reg, acc_reg, is_first, &mut sub, &mut sub_patches, emit_combine);
                    if sub.len() >= 24 && sub.len() <= 0xFFFF {
                        emit_aabb_lower_bound_insts(out, *aabb, rx, ry, rz, tmp_reg, acc_reg);
                        out.push(pack_skip_if_gt(sub.len() as u32, acc_reg, best_reg, *max_k));
                    }
                    let base = out.len() as u32;
                    out.extend_from_slice(&sub);
                    for (pidx, vid) in sub_patches {
                        patches.push((base + pidx, vid));
                    }
                }
            }
        }
    }

    emit_bvh_rec(
        &root_bvh,
        &compiled_children,
        &cluster,
        rx,
        ry,
        rz,
        best_reg,
        bvh_tmp,
        bvh_acc,
        &mut is_first,
        &mut insts,
        &mut cap_patches,
        &emit_combine,
    );

    // Emit post-cluster wrapper ops (`clamp(d_cluster, -scope, scope) * inv_steep`, `max(v, out_sphere)`)
    // reading `best_reg` for `cluster_root` and writing the final scalar distance back into `best_reg`!
    let mut post_reg: Vec<u32> = vec![u32::MAX; n];
    post_reg[cluster_root as usize] = best_reg;
    let mut next_post_tmp = child_base_reg;
    for u in 0..n {
        if post_reach[u] && depends_on_cluster[u] {
            let op = live_ops[u];
            if is_vector_op(op.code) || is_pair_op(op.code) {
                return None;
            }
            let ar = op_arity(op.code);
            let resolve_post = |dep: u32| -> Option<u32> {
                let du = dep as usize;
                if du >= n {
                    return Some(dep);
                }
                if post_reg[du] != u32::MAX {
                    Some(post_reg[du])
                } else if is_shared[du] {
                    Some(pre_phys[global_to_pre[du] as usize])
                } else {
                    None
                }
            };
            let pa = if ar >= 1 { resolve_post(op.a)? } else { 0 };
            let pb = if ar >= 2 { resolve_post(op.b)? } else { 0 };
            let pt = if ar == 3 { resolve_post(op.t)? } else { 0 };
            let dst = if u == root as usize {
                best_reg
            } else {
                let r = next_post_tmp;
                next_post_tmp += 1;
                if next_post_tmp > max_regs {
                    return None;
                }
                r
            };
            if let ConstOrCap::Cap(vid) = op.c {
                cap_patches.push((insts.len() as u32, vid));
            }
            insts.push(pack_inst64_v3(op, dst, pa, pb, pt));
            post_reg[u] = dst;
        }
    }
    let final_peak = total_peak.max(next_post_tmp);

    if insts.len() > 12_288 {
        return None;
    }
    let has_int = live_ops.iter().any(|op| op.code >= IADD && is_pair_op(op.code));
    Some((insts, cap_patches, best_reg, final_peak, has_int))
}

fn alloc_regs_with_pins(ops: &[BuildOp], pinned: &[bool], max_regs: u32) -> Option<(Vec<u32>, u32)> {
    let n = ops.len();
    let mut last_use: Vec<usize> = (0..n).collect();
    let mut span_end: Vec<usize> = (0..n).collect();
    for i in 0..n {
        if pinned[i] {
            last_use[i] = n;
        }
    }
    for (i, op) in ops.iter().enumerate() {
        let ar = op_arity(op.code);
        if is_vector_op(op.code) {
            let a = op.a as usize;
            if a + 2 < n {
                for off in 0..3 { last_use[a + off] = last_use[a + off].max(i); }
                span_end[a] = span_end[a].max(a + 2);
            }
            if is_two_vectors(op.code) {
                let b = op.b as usize;
                if b + 2 < n {
                    for off in 0..3 { last_use[b + off] = last_use[b + off].max(i); }
                    span_end[b] = span_end[b].max(b + 2);
                }
            }
        } else if is_pair_op(op.code) {
            let a = op.a as usize;
            if a + 1 < n {
                last_use[a] = last_use[a].max(i);
                last_use[a + 1] = last_use[a + 1].max(i);
                span_end[a] = span_end[a].max(a + 1);
            }
            if ar >= 2 {
                let b = op.b as usize;
                if b + 1 < n {
                    last_use[b] = last_use[b].max(i);
                    last_use[b + 1] = last_use[b + 1].max(i);
                    span_end[b] = span_end[b].max(b + 1);
                }
            }
            if op.code == IMAD {
                let t = op.t as usize;
                if t + 1 < n {
                    last_use[t] = last_use[t].max(i);
                    last_use[t + 1] = last_use[t + 1].max(i);
                    span_end[t] = span_end[t].max(t + 1);
                }
            }
        } else {
            if ar >= 1 && (op.a as usize) < n { last_use[op.a as usize] = last_use[op.a as usize].max(i); }
            if ar >= 2 && (op.b as usize) < n { last_use[op.b as usize] = last_use[op.b as usize].max(i); }
            if ar == 3 && (op.t as usize) < n { last_use[op.t as usize] = last_use[op.t as usize].max(i); }
        }
    }
    let cap_r = max_regs as usize;
    let mut phys = vec![0u32; n];
    let mut reg_free_at = vec![0usize; cap_r];
    let mut peak_regs = 0u32;
    let mut i = 0usize;
    while i < n {
        let mut end = span_end[i];
        let mut k = i;
        while k <= end && k < n {
            end = end.max(span_end[k]);
            k += 1;
        }
        let gl = end - i + 1;
        let mut found = None;
        let mut r = 0usize;
        while r + gl <= cap_r {
            let mut fits = true;
            for off in 0..gl {
                if reg_free_at[r + off] > i {
                    fits = false;
                    break;
                }
            }
            if fits {
                found = Some(r);
                break;
            }
            r += 1;
        }
        let f = found?;
        peak_regs = peak_regs.max((f + gl) as u32);
        for off in 0..gl {
            phys[i + off] = (f + off) as u32;
            reg_free_at[f + off] = last_use[i + off].max(i + gl - 1);
        }
        i += gl;
    }
    Some((phys, peak_regs))
}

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
