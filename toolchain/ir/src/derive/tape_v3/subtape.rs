use super::isa::*;
use super::super::*;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};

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

/// Live compact 32-bit Tape ISA v4-C emission (`FLAG_COMPACT_32`, 4 ops per `vec4u`).
pub(super) const EMIT_LIVE_COMPACT_32: bool = true;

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
    pub compact_tapes: u32,
    pub compact_vec4s_saved: u32,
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

        // 2. Emit call-stack-free compact 32-bit Tape v4-C when eligible (2x smaller bytecode,
        //    zero call stack); otherwise rewrite 64-bit tapes with SHA-256 `CALL_SUBTAPE`.
        let pending = std::mem::take(&mut self.pending);
        for (pi, mut p) in pending.into_iter().enumerate() {
            let pset = &patch_sets[pi];
            let orig_len = p.insts.len();
            let compact = if EMIT_LIVE_COMPACT_32 && orig_len <= 2048 {
                crate::tape::v4c::try_encode_compact_from_v3(
                    &p.insts,
                    &p.cap_patches,
                    &p.consts,
                    p.peak_regs,
                    p.use_acc,
                    p.has_int,
                )
            } else {
                None
            };
            if let Some(comp) = compact {
                let v3_v4 = (p.insts.len() + 1) / 2 + (p.consts.len() + 3) / 4;
                let c_v4 = comp.quads.len() + (comp.consts.len() + 3) / 4;
                self.compact_tapes += 1;
                self.compact_vec4s_saved += v3_v4.saturating_sub(c_v4) as u32;
                emit_wrapper_body(m, p, &[], Some(comp));
                continue;
            }
            let mut subtape_call_indices: Vec<u32> = Vec::new();
            if !p.use_acc && !subtape_map.is_empty() && orig_len >= BLOCK_LEN * 2 {
                let mut new_insts: Vec<(u32, u32)> = Vec::with_capacity(orig_len);
                let mut old_to_new: Vec<u32> = vec![0; orig_len];
                let mut dyn_steps = orig_len;
                let mut i = 0usize;
                while i < orig_len {
                    if i + BLOCK_LEN <= orig_len
                        && is_pure_subtape_slice(&p.insts[i..i + BLOCK_LEN], pset, i)
                    {
                        let hash = hash_insts(&p.insts[i..i + BLOCK_LEN]);
                        if let Some(&(sub_off, sub_len)) = subtape_map.get(&hash) {
                            // Never let subtape call overhead push an in-budget finish tape past
                            // `MAX_FIN_OPS` dynamic steps (which would truncate mid-tape on GPU).
                            if orig_len > MAX_FIN_OPS as usize || dyn_steps + 1 <= MAX_FIN_OPS as usize {
                                let call_idx = new_insts.len() as u32;
                                new_insts.push((CALL_SUBTAPE, (sub_off << 16) | (sub_len & 0xFFFF)));
                                subtape_call_indices.push(call_idx);
                                dyn_steps += 1;
                                i += BLOCK_LEN;
                                continue;
                            }
                        }
                    }
                    old_to_new[i] = new_insts.len() as u32;
                    new_insts.push(p.insts[i]);
                    i += 1;
                }
                // Guard against compressing an over-budget (`> MAX_FIN_OPS` dynamic) tape into a
                // compressed `<= MAX_FIN_OPS` static length, which would misroute it into the
                // `MAX_FIN_OPS`-step `finish_binned_128_cs` interpreter and truncate mid-execution.
                if orig_len > MAX_FIN_OPS as usize && new_insts.len() <= MAX_FIN_OPS as usize {
                    subtape_call_indices.clear();
                } else {
                    let calls = subtape_call_indices.len() as u32;
                    self.subtape_calls_emitted += calls;
                    self.insts_saved_by_subtapes += calls * (BLOCK_LEN as u32).saturating_sub(1);
                    for (idx, _) in &mut p.cap_patches {
                        *idx = old_to_new[*idx as usize];
                    }
                    p.insts = new_insts;
                }
            }
            emit_wrapper_body(m, p, &subtape_call_indices, None);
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
        // Phase 7: mine & certify Ring 2 Macro Definition Table (MDT) from real compiled field DAGs.
        let dag_slices: Vec<&[crate::tape::isa_mine::MineNode]> =
            mined_programs.iter().map(|(_, v)| v.as_slice()).collect();
        let r2_trace = crate::tape::isa_mine::WprofRing2Trace {
            total_frame_cycles: pgo_total_insts.max(1) as u64,
            target_tier_scalar_cap: 72,
            baseline_peak_scalars: 64,
            dynamic_op_counts: mined_isa
                .ops
                .iter()
                .map(|op| (op.opcode, op.score.max(u64::from(op.frequency))))
                .collect(),
            candidate_peak_scalars: std::collections::HashMap::new(),
        };
        let r2_report = crate::tape::isa_mine::mine_ring2_mdt_from_wprof(
            &dag_slices,
            &r2_trace,
            &crate::tape::isa_mine::Ring2AdmissionPolicy::default(),
        );
        debug_assert!(r2_report.table.certify().is_ok());
        let live_opcodes: std::collections::BTreeSet<u32> =
            mined_programs.iter().flat_map(|(_, v)| v.iter().map(|n| n.code)).collect();
        let (_pruned_wgsl, pruned_cases) =
            crate::tape::isa_mine::prune_cold_opcodes_wgsl(&mined_isa.wgsl_module, &live_opcodes);
        if std::env::var_os("WRELA_PGO_LOG").is_some() {
            eprintln!(
                "pgo tape_v4: wprof={} mined_ops={} r2_admitted={} r2_dyn_cut={:.1}% pruned_cases={} weighted_insts={} sparse_ch_saved={} subtape_calls={} subtape_saved={} compact_tapes={} compact_vec4s_saved={} superops[FBM3={} FMA={} ADD_C={} MUL_C={} FMS={} BOX_AX={} SQ_ADD={} LEN2={} HERMITE3={} SAT_FMA={} SMAX={} ABS_SIN={} AFFINE_P={} SMOOTHSTEP_C={} MIX_C={} SIN_C={}]",
                wprof.is_some(),
                mined_isa.ops.len(),
                r2_report.admitted.len(),
                r2_report.dynamic_op_reduction_frac * 100.0,
                pruned_cases,
                pgo_total_insts,
                pgo_sparse_saved,
                self.subtape_calls_emitted,
                self.insts_saved_by_subtapes,
                self.compact_tapes,
                self.compact_vec4s_saved,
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

fn emit_wrapper_body(
    m: &mut Module,
    p: PendingTapeV3,
    subtape_call_indices: &[u32],
    compact: Option<crate::tape::v4c::CompactEncoded<ValueId>>,
) {
    let u32t = m.types.u32();
    let is_compact = compact.is_some();
    let (consts_ref, op_vec4s, op_count, out_packed) = if let Some(comp) = compact {
        let count = comp.words.len() as u32;
        (comp.consts, comp.quads, count, p.out_packed | FLAG_COMPACT_32)
    } else {
        let mut op_vec4s: Vec<[u32; 4]> = Vec::with_capacity((p.insts.len() + 1) / 2);
        let mut oi = 0usize;
        while oi < p.insts.len() {
            let (w0a, w1a) = p.insts[oi];
            let (w0b, w1b) = if oi + 1 < p.insts.len() { p.insts[oi + 1] } else { (0, 0) };
            op_vec4s.push([w0a, w1a, w0b, w1b]);
            oi += 2;
        }
        (p.consts, op_vec4s, p.insts.len() as u32, p.out_packed)
    };
    let mut const_vec4s: Vec<[u32; 4]> = Vec::new();
    let mut ci = 0usize;
    while ci < consts_ref.len() {
        let c0 = consts_ref[ci].0.to_bits();
        let c1 = if ci + 1 < consts_ref.len() { consts_ref[ci + 1].0.to_bits() } else { 0 };
        let c2 = if ci + 2 < consts_ref.len() { consts_ref[ci + 2].0.to_bits() } else { 0 };
        let c3 = if ci + 3 < consts_ref.len() { consts_ref[ci + 3].0.to_bits() } else { 0 };
        const_vec4s.push([c0, c1, c2, c3]);
        ci += 4;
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
    for (idx, &(_, cap_opt)) in consts_ref.iter().enumerate() {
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

    // 3. Patch runtime capture floats directly into `w1` (64-bit v3 only; compact-32 patches `const_off`).
    if !is_compact {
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
    }

    // 4. Rebase any `CALL_SUBTAPE` targets by `subtape_base`.
    if !is_compact && !subtape_call_indices.is_empty() {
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

    let op_len_packed = op_count | ((p.sparse_mask & 0x7FFF) << 16);
    let op_len_v = g.let_(&mut body, u32t, Expr::Const(Const::U32(op_len_packed)));
    let out_packed_v = g.let_(&mut body, u32t, Expr::Const(Const::U32(out_packed)));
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

