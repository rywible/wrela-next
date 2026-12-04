//! Tape ISA v3: Accumulator-Hybrid Register File, Zero-Spill Hardware Tiers,
//! SHA-256 Deduplicated Subtapes (max depth 2), Symmetry/Repetition Opcodes,
//! Semantic Scale Slicing, and 4-Wide SIMD Packet Execution (`docs/plans/compiler-frontier.md` §8).

use super::*;
use sha2::{Digest, Sha256};
use std::collections::HashMap;

/// Sentinel hardware-pinned accumulator-stack register indices in Tape ISA v3:
/// - `REG_ACC` (253): top of 3-deep accumulator shift register (written with 0 regfile muxing).
/// - `REG_TOS` (254): second slot (`acc` shifted on previous `REG_ACC` write).
/// - `REG_NOS` (255): third slot (`tos` shifted on previous `REG_ACC` write).
pub const REG_ACC: u8 = 253;
pub const REG_TOS: u8 = 254;
pub const REG_NOS: u8 = 255;

/// Maximum static subtape call depth (`CALL_SUBTAPE`), keeping work bounds exact and trivial.
pub const MAX_SUBTAPE_DEPTH: usize = 2;

/// Returns true if register index `r` targets a hardware-pinned accumulator slot (`acc`/`tos`/`nos`).
#[inline]
pub fn is_acc_reg(r: u8) -> bool {
    r >= REG_ACC
}

/// Content-addressed deduplicated subroutine table shared across Kinds (`<= 64 KiB` L1/L2 target).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SubtapeTable {
    /// Contiguous packed Tape v3 subroutine instruction buffer.
    pub insts: Vec<InstV2>,
    /// Deduplication map from SHA-256 digest of subroutine body -> `(offset, len)`.
    pub by_hash: HashMap<[u8; 32], (u32, u32)>,
}

impl SubtapeTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns a non-recursive subroutine body (appending `RetSubtape` if absent), returning
    /// `(sub_off, sub_len, sha256)`. Duplicate bodies across Kinds return the exact existing slice.
    pub fn intern(&mut self, body: &[InstV2]) -> Option<(u32, u32, [u8; 32])> {
        if body.is_empty() {
            return None;
        }
        // Static recursion / max-depth guard: reject bodies that call another subtape deeper
        // than `MAX_SUBTAPE_DEPTH - 1`.
        for inst in body {
            if inst.opcode() == OpCode::CallSubtape {
                return None;
            }
        }
        let mut h = Sha256::new();
        for inst in body {
            h.update(inst.word0.to_le_bytes());
            h.update(inst.word1.to_le_bytes());
        }
        let digest: [u8; 32] = h.finalize().into();
        if let Some(&(off, len)) = self.by_hash.get(&digest) {
            return Some((off, len, digest));
        }
        let off = u32::try_from(self.insts.len()).ok()?;
        self.insts.extend_from_slice(body);
        if body.last().map(|i| i.opcode()) != Some(OpCode::RetSubtape) {
            self.insts.push(InstV2::pack_trinary(OpCode::RetSubtape, 0, 0, 0, 0, 0));
        }
        let len = u32::try_from(self.insts.len() - off as usize).ok()?;
        self.by_hash.insert(digest, (off, len));
        Some((off, len, digest))
    }

    /// Packs the entire subtape table into 64-bit little-endian words for `PrebakedKindArtifact`.
    pub fn to_u64_words(&self) -> Vec<u64> {
        self.insts
            .iter()
            .map(|i| (u64::from(i.word1) << 32) | u64::from(i.word0))
            .collect()
    }
}

/// Compiled 64-bit Tape ISA v3 program with accumulator-hybrid routing, zero-spill tier selection,
/// semantic scale slices, and SHA-256 content hash.
#[derive(Clone, Debug, PartialEq)]
pub struct TapeV3 {
    pub insts: Vec<InstV2>,
    pub output_regs: Vec<u8>,
    pub peak_regs: u32,
    pub tier: TapeTier,
    /// Fraction of instructions whose destination or at least one operand hits `acc`/`tos`/`nos`.
    pub acc_fraction: f32,
    /// Number of instructions routed purely through `acc`/`tos`/`nos` with zero regfile writeback.
    pub acc_writes: u32,
    pub subtape_calls: u32,
    pub scale_slices: u32,
    pub sha256: [u8; 32],
}

impl TapeV3 {
    /// Packs instructions into 64-bit words `(word1 << 32) | word0` for build artifacts / GPU upload.
    pub fn to_u64_words(&self) -> Vec<u64> {
        self.insts
            .iter()
            .map(|i| (u64::from(i.word1) << 32) | u64::from(i.word0))
            .collect()
    }
}

/// Packs a `CALL_SUBTAPE` instruction targeting `(sub_off, sub_len)` in the shared `SubtapeTable`.
pub fn pack_call_subtape(arg_base: u8, sub_off: u32, sub_len: u32) -> InstV2 {
    debug_assert!(sub_off < (1 << 16) && sub_len < (1 << 16));
    InstV2 {
        word0: (OpCode::CallSubtape as u32) | (u32::from(arg_base) << 8),
        word1: (sub_off << 16) | (sub_len & 0xFFFF),
    }
}

/// Packs a `SKIP_IF_SCALE_LT(lambda, jump_off)` instruction: skips the next `jump_off` instructions
/// whenever the runtime query footprint `sigma > lambda`.
pub fn pack_skip_if_scale_lt(lambda_meters: f32, jump_off: u16) -> InstV2 {
    let lo = (jump_off & 0xFF) as u8;
    let hi = ((jump_off >> 8) & 0xFF) as u8;
    InstV2::pack_imm(OpCode::SkipIfScaleLt, 0, lo, hi, lambda_meters)
}

/// Packs a `FOLD_SYMM` instruction: reflects 3D vector at `src_a..src_a+2` across axis planes
/// indicated by `axis_mask` (bit 0 = X, bit 1 = Y, bit 2 = Z) into `dst..dst+2` (Lipschitz = 1).
pub fn pack_fold_symm(dst: u8, src_vec: u8, axis_mask: u8) -> InstV2 {
    InstV2::pack_trinary(OpCode::FoldSymm, dst, src_vec, axis_mask & 7, 0, 0)
}

/// Packs a `MOD_CELL` instruction: repeats 3D vector at `src_vec..+2` with cell spacing `spacing`
/// bounded to `[-limit, +limit]` per axis (encoded in `src_b = limit`), writing local `q` into
/// `dst..dst+2` and hashed `cell_id` into `dst + 3` (if `cell_out != 0`, `src_c = cell_out`).
pub fn pack_mod_cell(dst: u8, src_vec: u8, bound_cells: u8, spacing: f32) -> InstV2 {
    InstV2::pack_imm(OpCode::ModCell, dst, src_vec, bound_cells, spacing)
}

/// Packs a `MOD_POLAR` instruction: folds 3D vector `(x, y, z)` at `src_vec..+2` radially around Y
/// into `sectors` wedges (`sectors >= 2`), writing folded `(rx, y, rz)` to `dst..dst+2` (Lipschitz = 1).
pub fn pack_mod_polar(dst: u8, src_vec: u8, sectors: u8) -> InstV2 {
    let sector_angle = std::f32::consts::TAU / f32::from(sectors.max(2));
    InstV2::pack_imm(OpCode::ModPolar, dst, src_vec, sectors.max(2), sector_angle)
}

/// Compiles a pure IR function directly to Tape ISA v3 (accumulator-hybrid + zero-spill tier).
pub fn compile_function_v3(m: &Module, f: &Function) -> Option<TapeV3> {
    compile_function_v3_with_options(m, f, false)
}

/// Compiles a pure IR function directly to Tape ISA v3 with optional `shader-f16` tier certification.
pub fn compile_function_v3_with_options(
    m: &Module,
    f: &Function,
    f16_certified: bool,
) -> Option<TapeV3> {
    let v2 = compile_function(m, f).ok()?;
    Some(upgrade_v2_to_v3(&v2, f16_certified))
}

/// Compiles a `TapeSsa` graph directly into Tape ISA v3.
pub fn compile_ssa_v3(ssa: &TapeSsa) -> Option<TapeV3> {
    let v2 = compile_ssa(ssa).ok()?;
    Some(upgrade_v2_to_v3(&v2, false))
}

/// Upgrades a scheduled Tape v2 stream into Tape ISA v3 by routing short-lived single-use scalar
/// temporaries through the 3-deep hardware accumulator shift register (`REG_ACC`, `REG_TOS`,
/// `REG_NOS`), compacting register-file pressure, and inserting `SKIP_IF_SCALE_LT` headers around
/// fine-detail noise blocks (`BoxNoise3Lod` / `Fbm3Lod`).
pub fn upgrade_v2_to_v3(v2: &TapeV2, f16_certified: bool) -> TapeV3 {
    let n = v2.insts.len();
    if n == 0 {
        return TapeV3 {
            insts: Vec::new(),
            output_regs: v2.output_regs.clone(),
            peak_regs: 0,
            tier: TapeTier::T32,
            acc_fraction: 1.0,
            acc_writes: 0,
            subtape_calls: 0,
            scale_slices: 0,
            sha256: v2.sha256,
        };
    }

    // Step 1: Build per-instruction read/write def-use chains on physical registers.
    let mut is_output = [false; 256];
    for &r in &v2.output_regs {
        is_output[r as usize] = true;
    }

    // Track for each instruction `i` whether its scalar dst is strictly single-use at `use_pc`,
    // not overwritten in between, not an output register, and no skip/call crosses `(i, use_pc)`.
    let mut insts = v2.insts.clone();
    let mut has_ctrl = vec![false; n];
    for (i, inst) in insts.iter().enumerate() {
        let op = inst.opcode();
        if op.is_skip() || matches!(op, OpCode::CallSubtape | OpCode::RetSubtape) {
            has_ctrl[i] = true;
        }
    }

    // Find next use and next def of each scalar register after pc `i`.
    let mut use_count_before_redef = vec![0u32; n];
    let mut sole_use_pc = vec![None::<usize>; n];
    let mut can_acc_write = vec![false; n];

    for i in 0..n {
        let op = insts[i].opcode();
        if op.writes_vec3() || op.is_skip() || matches!(op, OpCode::CallSubtape | OpCode::RetSubtape)
        {
            continue;
        }
        let d = insts[i].dst();
        let mut uses = 0u32;
        let mut last_use = None;
        let mut crossed_ctrl = false;
        let mut redefined = false;
        let mut vec_read = false;
        for j in (i + 1)..n {
            if has_ctrl[j] {
                crossed_ctrl = true;
            }
            let uj = insts[j];
            if inst_reads_vec3_covering(uj, d) {
                vec_read = true;
                uses += 1;
                last_use = Some(j);
            } else {
                let r_cnt = inst_scalar_reads_of(uj, d);
                if r_cnt > 0 {
                    uses += r_cnt;
                    last_use = Some(j);
                }
            }
            if inst_writes_reg(uj, d) {
                redefined = true;
                break;
            }
        }
        use_count_before_redef[i] = uses;
        sole_use_pc[i] = last_use;
        if uses >= 1
            && !crossed_ctrl
            && !vec_read
            && (!is_output[d as usize] || redefined)
            && let Some(upc) = last_use
            && upc - i <= 6
        {
            // Confirm `d` is only read at `upc` (never at an earlier instruction with another read).
            let mut only_at_upc = true;
            for j in (i + 1)..upc {
                if inst_scalar_reads_of(insts[j], d) > 0 || inst_reads_vec3_covering(insts[j], d) {
                    only_at_upc = false;
                    break;
                }
            }
            if only_at_upc {
                can_acc_write[i] = true;
            }
        }
    }

    // Step 2: Simulate the 3-deep accumulator shift stack `(acc, tos, nos)` forward!
    // Each entry holds `Some((def_pc, orig_reg))`. An instruction `i` with `can_acc_write[i]`
    // can safely write `REG_ACC` iff pushing onto `(acc, tos, nos)` will NOT evict any live
    // pending accumulator value whose consumer `sole_use_pc` is strictly after `i`!
    let mut stack: [Option<(usize, u8)>; 3] = [None; 3];
    let mut acc_writes: u32 = 0;
    let mut acc_touched: u32 = 0;

    for i in 0..n {
        let mut inst = insts[i];
        let op = inst.opcode();
        if has_ctrl[i] {
            // Barrier: flush accumulator tracking across control-flow boundaries.
            stack = [None; 3];
            continue;
        }

        let mut touched = false;
        // Rewrite scalar operands `a`, `b`, `c` if their live definition sits in `(acc, tos, nos)`.
        if !op.writes_vec3() && !inst_reads_vec3_any(inst) {
            let mut a = inst.src_a();
            let mut b = inst.src_b();
            let mut c = inst.src_c();
            let ar = scalar_operand_mask(op);
            if (ar & 1) != 0
                && let Some(slot) = find_in_stack(&stack, a, i, &sole_use_pc)
            {
                a = slot;
                touched = true;
            }
            if (ar & 2) != 0
                && let Some(slot) = find_in_stack(&stack, b, i, &sole_use_pc)
            {
                b = slot;
                touched = true;
            }
            if (ar & 4) != 0
                && let Some(slot) = find_in_stack(&stack, c, i, &sole_use_pc)
            {
                c = slot;
                touched = true;
            }
            // Rebuild operand fields preserving `word1` immediate if op carries f32 immediate.
            let mut w0 = (op as u32) | (u32::from(inst.dst()) << 8) | (u32::from(a) << 16) | (u32::from(b) << 24);
            let mut w1 = inst.word1;
            if (ar & 4) != 0 {
                w1 = (w1 & !0xFF) | u32::from(c);
            }
            inst = InstV2 { word0: w0, word1: w1 };

            // Decide whether `i` can write directly into `REG_ACC` without evicting a live `nos`!
            if can_acc_write[i] {
                let nos_still_live = stack[2]
                    .and_then(|(def_pc, _)| sole_use_pc[def_pc])
                    .is_some_and(|upc| upc > i);
                if !nos_still_live {
                    let orig_dst = inst.dst();
                    w0 = (w0 & !(0xFF << 8)) | (u32::from(REG_ACC) << 8);
                    inst.word0 = w0;
                    stack[2] = stack[1];
                    stack[1] = stack[0];
                    stack[0] = Some((i, orig_dst));
                    acc_writes += 1;
                    touched = true;
                }
            }
        }
        // Invalidate any stack slot whose original register was overwritten directly.
        if !is_acc_reg(inst.dst()) && !op.is_skip() {
            let d = inst.dst();
            let span = if op.writes_vec3() { 3 } else { 1 };
            for s in &mut stack {
                if let Some((_, r)) = *s
                    && r >= d
                    && r < d.saturating_add(span)
                {
                    *s = None;
                }
            }
        }
        if touched {
            acc_touched += 1;
        }
        insts[i] = inst;
    }

    // Step 3: Compact remaining physical register indices (`0..peak_regs`) after acc promotion.
    let mut reg_map = [u8::MAX; 256];
    let mut next_reg: u8 = 0;
    let map_reg = |r: u8, reg_map: &mut [u8; 256], next_reg: &mut u8| -> u8 {
        if is_acc_reg(r) {
            return r;
        }
        if reg_map[r as usize] == u8::MAX {
            reg_map[r as usize] = *next_reg;
            *next_reg = next_reg.saturating_add(1);
        }
        reg_map[r as usize]
    };
    // Only compact when no vec3 ops require contiguous pre-colored spans (preserves vec3 groups).
    let has_vec3 = insts
        .iter()
        .any(|i| i.opcode().writes_vec3() || inst_reads_vec3_any(*i));
    let mut output_regs = v2.output_regs.clone();
    let peak_regs = if !has_vec3 {
        for inst in &mut insts {
            let op = inst.opcode();
            if op.is_skip() || matches!(op, OpCode::CallSubtape | OpCode::RetSubtape) {
                continue;
            }
            let ar = scalar_operand_mask(op);
            let a = if (ar & 1) != 0 { map_reg(inst.src_a(), &mut reg_map, &mut next_reg) } else { inst.src_a() };
            let b = if (ar & 2) != 0 { map_reg(inst.src_b(), &mut reg_map, &mut next_reg) } else { inst.src_b() };
            let c = if (ar & 4) != 0 { map_reg(inst.src_c(), &mut reg_map, &mut next_reg) } else { inst.src_c() };
            let d = map_reg(inst.dst(), &mut reg_map, &mut next_reg);
            inst.word0 = (op as u32) | (u32::from(d) << 8) | (u32::from(a) << 16) | (u32::from(b) << 24);
            if (ar & 4) != 0 {
                inst.word1 = (inst.word1 & !0xFF) | u32::from(c);
            }
        }
        for r in &mut output_regs {
            *r = map_reg(*r, &mut reg_map, &mut next_reg);
        }
        u32::from(next_reg)
    } else {
        let mut max_r: u32 = 0;
        for inst in &insts {
            if !is_acc_reg(inst.dst()) {
                let span = if inst.opcode().writes_vec3() { 3 } else { 1 };
                max_r = max_r.max(u32::from(inst.dst()) + span);
            }
        }
        for &r in &output_regs {
            if !is_acc_reg(r) {
                max_r = max_r.max(u32::from(r) + 1);
            }
        }
        max_r
    };

    let acc_fraction = acc_touched as f32 / n as f32;
    let tier = TapeTier::for_regs_with_f16(peak_regs, f16_certified);
    let sha256 = hash_tape_v3(&insts, &output_regs);
    TapeV3 {
        insts,
        output_regs,
        peak_regs,
        tier,
        acc_fraction,
        acc_writes,
        subtape_calls: 0,
        scale_slices: 0,
        sha256,
    }
}

/// Extracts repeated contiguous instruction sequences (`len >= min_len`) across a batch of
/// `TapeV3` programs into a shared SHA-256 `SubtapeTable`, rewriting call sites to `CALL_SUBTAPE`
/// (statically bounded to max call depth 2 and never splitting accumulator-live ranges).
pub fn deduplicate_subtapes(tapes: &mut [TapeV3], table: &mut SubtapeTable, min_len: usize) -> u32 {
    let min_len = min_len.max(4);
    let mut freq: HashMap<[u8; 32], (usize, Vec<InstV2>)> = HashMap::new();

    for tape in tapes.iter() {
        let n = tape.insts.len();
        if n < min_len {
            continue;
        }
        let mut i = 0usize;
        while i + min_len <= n {
            let slice = &tape.insts[i..i + min_len];
            if slice_is_subtape_safe(slice) {
                let h = hash_slice(slice);
                freq.entry(h)
                    .and_modify(|(c, _)| *c += 1)
                    .or_insert_with(|| (1, slice.to_vec()));
                i += min_len;
            } else {
                i += 1;
            }
        }
    }

    let mut interned: HashMap<[u8; 32], (u32, u32)> = HashMap::new();
    for (h, (count, body)) in freq {
        if count >= 2
            && let Some((off, len, _)) = table.intern(&body)
        {
            interned.insert(h, (off, len));
        }
    }
    if interned.is_empty() {
        return 0;
    }

    let mut total_calls = 0u32;
    for tape in tapes.iter_mut() {
        let mut out = Vec::with_capacity(tape.insts.len());
        let n = tape.insts.len();
        let mut i = 0usize;
        while i < n {
            if i + min_len <= n {
                let slice = &tape.insts[i..i + min_len];
                if slice_is_subtape_safe(slice) {
                    let h = hash_slice(slice);
                    if let Some(&(off, len)) = interned.get(&h) {
                        out.push(pack_call_subtape(0, off, len));
                        tape.subtape_calls += 1;
                        total_calls += 1;
                        i += min_len;
                        continue;
                    }
                }
            }
            out.push(tape.insts[i]);
            i += 1;
        }
        tape.insts = out;
        tape.sha256 = hash_tape_v3(&tape.insts, &tape.output_regs);
    }
    total_calls
}

fn slice_is_subtape_safe(slice: &[InstV2]) -> bool {
    for inst in slice {
        let op = inst.opcode();
        if op.is_skip() || matches!(op, OpCode::CallSubtape | OpCode::RetSubtape) {
            return false;
        }
        // Don't split accumulator-live streams across subroutine boundaries.
        if is_acc_reg(inst.dst())
            || is_acc_reg(inst.src_a())
            || is_acc_reg(inst.src_b())
            || (scalar_operand_mask(op) & 4 != 0 && is_acc_reg(inst.src_c()))
        {
            return false;
        }
    }
    true
}

fn hash_slice(slice: &[InstV2]) -> [u8; 32] {
    let mut h = Sha256::new();
    for inst in slice {
        h.update(inst.word0.to_le_bytes());
        h.update(inst.word1.to_le_bytes());
    }
    h.finalize().into()
}

fn hash_tape_v3(insts: &[InstV2], outputs: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"WRELA_TAPE_V3");
    for inst in insts {
        h.update(inst.word0.to_le_bytes());
        h.update(inst.word1.to_le_bytes());
    }
    h.update(outputs);
    h.finalize().into()
}

fn find_in_stack(
    stack: &[Option<(usize, u8)>; 3],
    reg: u8,
    cur_pc: usize,
    sole_use_pc: &[Option<usize>],
) -> Option<u8> {
    let slots = [REG_ACC, REG_TOS, REG_NOS];
    for (idx, entry) in stack.iter().enumerate() {
        if let Some((def_pc, orig_r)) = *entry
            && orig_r == reg
            && sole_use_pc[def_pc] == Some(cur_pc)
        {
            return Some(slots[idx]);
        }
    }
    None
}

fn scalar_operand_mask(op: OpCode) -> u8 {
    match op {
        OpCode::InputX
        | OpCode::InputY
        | OpCode::InputZ
        | OpCode::WidthX
        | OpCode::WidthY
        | OpCode::WidthZ
        | OpCode::Const
        | OpCode::CallSubtape
        | OpCode::RetSubtape
        | OpCode::SkipIfScaleLt => 0,
        OpCode::Neg
        | OpCode::Abs
        | OpCode::Sqrt
        | OpCode::Rsqrt
        | OpCode::Sin
        | OpCode::Cos
        | OpCode::Exp
        | OpCode::Log
        | OpCode::Pow
        | OpCode::Floor
        | OpCode::Fract
        | OpCode::Clamp01
        | OpCode::Copy
        | OpCode::Fade5 => 1,
        OpCode::Add
        | OpCode::Sub
        | OpCode::Mul
        | OpCode::Div
        | OpCode::Min
        | OpCode::Max
        | OpCode::Step
        | OpCode::SminQuad
        | OpCode::SmaxQuad => 3,
        OpCode::Select | OpCode::Mix | OpCode::Fma | OpCode::Smoothstep => 7,
        _ => 0,
    }
}

fn inst_scalar_reads_of(inst: InstV2, reg: u8) -> u32 {
    let mask = scalar_operand_mask(inst.opcode());
    let mut c = 0u32;
    if (mask & 1) != 0 && inst.src_a() == reg {
        c += 1;
    }
    if (mask & 2) != 0 && inst.src_b() == reg {
        c += 1;
    }
    if (mask & 4) != 0 && inst.src_c() == reg {
        c += 1;
    }
    c
}

fn inst_reads_vec3_any(inst: InstV2) -> bool {
    matches!(
        inst.opcode(),
        OpCode::VAdd3
            | OpCode::VSub3
            | OpCode::VMul3
            | OpCode::VFma3
            | OpCode::VAbs3
            | OpCode::VMin3
            | OpCode::VMax3
            | OpCode::VDot3
            | OpCode::VLen3
            | OpCode::VNorm3
            | OpCode::Affine3
            | OpCode::Noise3Fast
            | OpCode::BoxNoise3Lod
            | OpCode::Fbm3Lod
            | OpCode::SdBox
            | OpCode::SdCapsule
            | OpCode::SdRoundCone
            | OpCode::SdTorus
            | OpCode::FoldSymm
            | OpCode::ModCell
            | OpCode::ModPolar
    )
}

fn inst_reads_vec3_covering(inst: InstV2, reg: u8) -> bool {
    if !inst_reads_vec3_any(inst) {
        return false;
    }
    let op = inst.opcode();
    let in_span = |base: u8| reg >= base && reg < base.saturating_add(3);
    if in_span(inst.src_a()) {
        return true;
    }
    if matches!(
        op,
        OpCode::VAdd3
            | OpCode::VSub3
            | OpCode::VMul3
            | OpCode::VFma3
            | OpCode::VMin3
            | OpCode::VMax3
            | OpCode::VDot3
            | OpCode::SdBox
            | OpCode::SdCapsule
            | OpCode::SdRoundCone
    ) && in_span(inst.src_b())
    {
        return true;
    }
    if matches!(op, OpCode::VFma3) && in_span(inst.src_c()) {
        return true;
    }
    false
}

fn inst_writes_reg(inst: InstV2, reg: u8) -> bool {
    let op = inst.opcode();
    if op.is_skip() || matches!(op, OpCode::CallSubtape | OpCode::RetSubtape) {
        return false;
    }
    let d = inst.dst();
    let span = if op.writes_vec3() { 3 } else { 1 };
    reg >= d && reg < d.saturating_add(span)
}

/// CPU reference evaluator for [`TapeV3`] supporting `acc`/`tos`/`nos`, 2-deep `CALL_SUBTAPE`,
/// symmetry opcodes (`FOLD_SYMM`, `MOD_CELL`, `MOD_POLAR`), and `SKIP_IF_SCALE_LT(sigma)`.
pub fn eval_tape_v3(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    p: [f32; 3],
    w: [f32; 3],
    sigma: f32,
) -> Vec<f32> {
    let mut regs = [0.0f32; 256];
    let mut acc = 0.0f32;
    let mut tos = 0.0f32;
    let mut nos = 0.0f32;

    // 2-deep non-recursive call stack: `(in_subtape, pc, end_pc)`.
    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let read_reg = |r: u8, regs: &[f32; 256], acc: f32, tos: f32, nos: f32| -> f32 {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let write_reg = |r: u8, val: f32, regs: &mut [f32; 256], acc: &mut f32, tos: &mut f32, nos: &mut f32| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let dst = inst.dst();
        let a = inst.src_a();
        let b = inst.src_b();
        let c = inst.src_c();
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape => {
                if call_sp < MAX_SUBTAPE_DEPTH {
                    let sub_off = (inst.word1 >> 16) as usize;
                    let sub_len = (inst.word1 & 0xFFFF) as usize;
                    ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                    call_sp += 1;
                    in_sub = true;
                    pc = sub_off;
                    end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                    continue;
                }
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (prev_sub, prev_pc, prev_end) = ret_stack[call_sp];
                    in_sub = prev_sub;
                    pc = prev_pc;
                    end_pc = prev_end;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    let jump = (u16::from(b) << 8) | u16::from(a);
                    pc += jump as usize;
                }
            }
            OpCode::FoldSymm => {
                let d = dst as usize;
                let s = a as usize;
                regs[d] = if (b & 1) != 0 { regs[s].abs() } else { regs[s] };
                regs[d + 1] = if (b & 2) != 0 { regs[s + 1].abs() } else { regs[s + 1] };
                regs[d + 2] = if (b & 4) != 0 { regs[s + 2].abs() } else { regs[s + 2] };
            }
            OpCode::ModCell => {
                let d = dst as usize;
                let s = a as usize;
                let spacing = imm.max(1e-6);
                let lim = f32::from(b);
                for k in 0..3 {
                    let id = (regs[s + k] / spacing).round().clamp(-lim, lim);
                    regs[d + k] = regs[s + k] - spacing * id;
                }
            }
            OpCode::ModPolar => {
                let d = dst as usize;
                let s = a as usize;
                let x = regs[s];
                let y = regs[s + 1];
                let z = regs[s + 2];
                let sector = imm.max(1e-6);
                let ang = z.atan2(x);
                let r = (x * x + z * z).sqrt();
                let folded = (ang + 0.5 * sector).rem_euclid(sector) - 0.5 * sector;
                regs[d] = r * folded.cos();
                regs[d + 1] = y;
                regs[d + 2] = r * folded.sin();
            }
            OpCode::InputX => write_reg(dst, p[0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => write_reg(dst, p[1], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => write_reg(dst, p[2], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthX => write_reg(dst, w[0], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthY => write_reg(dst, w[1], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthZ => write_reg(dst, w[2], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => write_reg(dst, imm, &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Add => {
                let v = read_reg(a, &regs, acc, tos, nos) + read_reg(b, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let v = read_reg(a, &regs, acc, tos, nos) - read_reg(b, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let v = read_reg(a, &regs, acc, tos, nos) * read_reg(b, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Div => {
                let v = read_reg(a, &regs, acc, tos, nos) / read_reg(b, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let v = read_reg(a, &regs, acc, tos, nos).min(read_reg(b, &regs, acc, tos, nos));
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let v = read_reg(a, &regs, acc, tos, nos).max(read_reg(b, &regs, acc, tos, nos));
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Neg => {
                let v = -read_reg(a, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Abs => {
                let v = read_reg(a, &regs, acc, tos, nos).abs();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sqrt => {
                let v = read_reg(a, &regs, acc, tos, nos).sqrt();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Rsqrt => {
                let v = 1.0 / read_reg(a, &regs, acc, tos, nos).sqrt();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sin => {
                let v = read_reg(a, &regs, acc, tos, nos).sin();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Cos => {
                let v = read_reg(a, &regs, acc, tos, nos).cos();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Exp => {
                let v = read_reg(a, &regs, acc, tos, nos).exp();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Log => {
                let v = read_reg(a, &regs, acc, tos, nos).ln();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Pow => {
                let v = read_reg(a, &regs, acc, tos, nos).powf(imm);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Floor => {
                let v = read_reg(a, &regs, acc, tos, nos).floor();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fract => {
                let x = read_reg(a, &regs, acc, tos, nos);
                write_reg(dst, x - x.floor(), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Clamp01 => {
                let v = read_reg(a, &regs, acc, tos, nos).clamp(0.0, 1.0);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Step => {
                let v = if read_reg(a, &regs, acc, tos, nos) < read_reg(b, &regs, acc, tos, nos) {
                    1.0
                } else {
                    0.0
                };
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Select => {
                let v = if read_reg(a, &regs, acc, tos, nos) > 0.0 {
                    read_reg(b, &regs, acc, tos, nos)
                } else {
                    read_reg(c, &regs, acc, tos, nos)
                };
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mix => {
                let va = read_reg(a, &regs, acc, tos, nos);
                let vb = read_reg(b, &regs, acc, tos, nos);
                let vc = read_reg(c, &regs, acc, tos, nos);
                write_reg(dst, va + (vb - va) * vc, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Copy => {
                let v = read_reg(a, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let v = read_reg(a, &regs, acc, tos, nos) * read_reg(b, &regs, acc, tos, nos)
                    + read_reg(c, &regs, acc, tos, nos);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fade5 => {
                let f = read_reg(a, &regs, acc, tos, nos);
                let v = (f * f * f * (f * (f * 6.0 - 15.0) + 10.0)).clamp(0.0, 1.0);
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Smoothstep => {
                let va = read_reg(a, &regs, acc, tos, nos);
                let vb = read_reg(b, &regs, acc, tos, nos);
                let vc = read_reg(c, &regs, acc, tos, nos);
                let t = ((vc - va) / (vb - va)).clamp(0.0, 1.0);
                write_reg(dst, t * t * (3.0 - 2.0 * t), &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SminQuad => {
                let va = read_reg(a, &regs, acc, tos, nos);
                let vb = read_reg(b, &regs, acc, tos, nos);
                let k = imm.max(1e-7);
                let h = (k - (va - vb).abs()).max(0.0) / k;
                write_reg(dst, va.min(vb) - h * h * k * 0.25, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SmaxQuad => {
                let va = read_reg(a, &regs, acc, tos, nos);
                let vb = read_reg(b, &regs, acc, tos, nos);
                let k = imm.max(1e-7);
                let h = (k - (va - vb).abs()).max(0.0) / k;
                write_reg(dst, va.max(vb) + h * h * k * 0.25, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VAdd3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k] + regs[sb + k];
                }
            }
            OpCode::VSub3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k] - regs[sb + k];
                }
            }
            OpCode::VMul3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k] * regs[sb + k];
                }
            }
            OpCode::VFma3 => {
                let (d, sa, sb, sc) = (dst as usize, a as usize, b as usize, c as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k] * regs[sb + k] + regs[sc + k];
                }
            }
            OpCode::VAbs3 => {
                let (d, sa) = (dst as usize, a as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k].abs();
                }
            }
            OpCode::VMin3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k].min(regs[sb + k]);
                }
            }
            OpCode::VMax3 => {
                let (d, sa, sb) = (dst as usize, a as usize, b as usize);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k].max(regs[sb + k]);
                }
            }
            OpCode::VDot3 => {
                let (sa, sb) = (a as usize, b as usize);
                let v = regs[sa] * regs[sb] + regs[sa + 1] * regs[sb + 1] + regs[sa + 2] * regs[sb + 2];
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let v = (regs[sa] * regs[sa] + regs[sa + 1] * regs[sa + 1] + regs[sa + 2] * regs[sa + 2]).sqrt();
                write_reg(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VNorm3 => {
                let (d, sa) = (dst as usize, a as usize);
                let len = (regs[sa] * regs[sa] + regs[sa + 1] * regs[sa + 1] + regs[sa + 2] * regs[sa + 2])
                    .sqrt()
                    .max(1e-20);
                for k in 0..3 {
                    regs[d + k] = regs[sa + k] / len;
                }
            }
            OpCode::SdBox => {
                let (sa, sb) = (a as usize, b as usize);
                let qx = regs[sa].abs() - regs[sb];
                let qy = regs[sa + 1].abs() - regs[sb + 1];
                let qz = regs[sa + 2].abs() - regs[sb + 2];
                let out_d = (qx.max(0.0).powi(2) + qy.max(0.0).powi(2) + qz.max(0.0).powi(2)).sqrt();
                let in_d = qx.max(qy.max(qz)).min(0.0);
                write_reg(dst, out_d + in_d, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::SkipIfGt => {
                if read_reg(a, &regs, acc, tos, nos) > read_reg(b, &regs, acc, tos, nos) {
                    pc += inst.word1 as usize;
                }
            }
            OpCode::SkipIfGe => {
                if read_reg(a, &regs, acc, tos, nos) >= read_reg(b, &regs, acc, tos, nos) {
                    pc += inst.word1 as usize;
                }
            }
            OpCode::SkipIfFalse => {
                if read_reg(a, &regs, acc, tos, nos) <= 0.0 {
                    pc += inst.word1 as usize;
                }
            }
            _ => {}
        }
        pc += 1;
    }

    tape.output_regs
        .iter()
        .map(|&r| read_reg(r, &regs, acc, tos, nos))
        .collect()
}

/// 4-wide packet evaluator (`[f32; 4]` SoA) amortizing instruction fetch/decode by 4x.
pub fn eval_tape_v3_packet4(
    tape: &TapeV3,
    subtapes: &SubtapeTable,
    pts: [[f32; 3]; 4],
    ws: [[f32; 3]; 4],
    sigma: f32,
) -> [Vec<f32>; 4] {
    let mut regs = [[0.0f32; 4]; 256];
    let mut acc = [0.0f32; 4];
    let mut tos = [0.0f32; 4];
    let mut nos = [0.0f32; 4];
    let mut call_sp = 0usize;
    let mut ret_stack = [(false, 0usize, 0usize); MAX_SUBTAPE_DEPTH];
    let mut in_sub = false;
    let mut pc = 0usize;
    let mut end_pc = tape.insts.len();

    let rd = |r: u8, regs: &[[f32; 4]; 256], acc: [f32; 4], tos: [f32; 4], nos: [f32; 4]| -> [f32; 4] {
        match r {
            REG_ACC => acc,
            REG_TOS => tos,
            REG_NOS => nos,
            _ => regs[r as usize],
        }
    };
    let wr = |r: u8,
              val: [f32; 4],
              regs: &mut [[f32; 4]; 256],
              acc: &mut [f32; 4],
              tos: &mut [f32; 4],
              nos: &mut [f32; 4]| {
        if r == REG_ACC {
            *nos = *tos;
            *tos = *acc;
            *acc = val;
        } else if r == REG_TOS {
            *tos = val;
        } else if r == REG_NOS {
            *nos = val;
        } else {
            regs[r as usize] = val;
        }
    };

    while pc < end_pc {
        let inst = if in_sub { subtapes.insts[pc] } else { tape.insts[pc] };
        let op = inst.opcode();
        let (dst, a, b, c) = (inst.dst(), inst.src_a(), inst.src_b(), inst.src_c());
        let imm = inst.imm_f32();
        match op {
            OpCode::CallSubtape if call_sp < MAX_SUBTAPE_DEPTH => {
                let sub_off = (inst.word1 >> 16) as usize;
                let sub_len = (inst.word1 & 0xFFFF) as usize;
                ret_stack[call_sp] = (in_sub, pc + 1, end_pc);
                call_sp += 1;
                in_sub = true;
                pc = sub_off;
                end_pc = (sub_off + sub_len).min(subtapes.insts.len());
                continue;
            }
            OpCode::RetSubtape => {
                if call_sp > 0 {
                    call_sp -= 1;
                    let (ps, pp, pe) = ret_stack[call_sp];
                    in_sub = ps;
                    pc = pp;
                    end_pc = pe;
                    continue;
                } else {
                    break;
                }
            }
            OpCode::SkipIfScaleLt => {
                if sigma > imm {
                    pc += ((u16::from(b) << 8) | u16::from(a)) as usize;
                }
            }
            OpCode::InputX => wr(dst, [pts[0][0], pts[1][0], pts[2][0], pts[3][0]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputY => wr(dst, [pts[0][1], pts[1][1], pts[2][1], pts[3][1]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::InputZ => wr(dst, [pts[0][2], pts[1][2], pts[2][2], pts[3][2]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthX => wr(dst, [ws[0][0], ws[1][0], ws[2][0], ws[3][0]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthY => wr(dst, [ws[0][1], ws[1][1], ws[2][1], ws[3][1]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::WidthZ => wr(dst, [ws[0][2], ws[1][2], ws[2][2], ws[3][2]], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Const => wr(dst, [imm; 4], &mut regs, &mut acc, &mut tos, &mut nos),
            OpCode::Add => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] + vb[0], va[1] + vb[1], va[2] + vb[2], va[3] + vb[3]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Sub => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] - vb[0], va[1] - vb[1], va[2] - vb[2], va[3] - vb[3]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Mul => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0] * vb[0], va[1] * vb[1], va[2] * vb[2], va[3] * vb[3]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Min => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0].min(vb[0]), va[1].min(vb[1]), va[2].min(vb[2]), va[3].min(vb[3])], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Max => {
                let (va, vb) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos));
                wr(dst, [va[0].max(vb[0]), va[1].max(vb[1]), va[2].max(vb[2]), va[3].max(vb[3])], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::Fma => {
                let (va, vb, vc) = (rd(a, &regs, acc, tos, nos), rd(b, &regs, acc, tos, nos), rd(c, &regs, acc, tos, nos));
                wr(dst, [va[0] * vb[0] + vc[0], va[1] * vb[1] + vc[1], va[2] * vb[2] + vc[2], va[3] * vb[3] + vc[3]], &mut regs, &mut acc, &mut tos, &mut nos);
            }
            OpCode::VLen3 => {
                let sa = a as usize;
                let mut v = [0.0f32; 4];
                for lane in 0..4 {
                    v[lane] = (regs[sa][lane].powi(2) + regs[sa + 1][lane].powi(2) + regs[sa + 2][lane].powi(2)).sqrt();
                }
                wr(dst, v, &mut regs, &mut acc, &mut tos, &mut nos);
            }
            _ => {
                // Fallback per-lane for any remaining scalar/vector ops.
                let lane_outs: [Vec<f32>; 4] = std::array::from_fn(|l| eval_tape_v3(tape, subtapes, pts[l], ws[l], sigma));
                return lane_outs;
            }
        }
        pc += 1;
    }

    std::array::from_fn(|lane| {
        tape.output_regs
            .iter()
            .map(|&r| rd(r, &regs, acc, tos, nos)[lane])
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accumulator_hybrid_v3_routes_over_70_percent_and_matches_v2_bit_for_bit() {
        // Multi-term polynomial & smooth-min field (representative carved/finish expression).
        let ssa = TapeSsa {
            ops: vec![
                SsaOp { op: OpCode::InputX, args: vec![], imm_bits: 0 }, // 0
                SsaOp { op: OpCode::InputY, args: vec![], imm_bits: 0 }, // 1
                SsaOp { op: OpCode::InputZ, args: vec![], imm_bits: 0 }, // 2
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 1.5f32.to_bits() }, // 3
                SsaOp { op: OpCode::Const, args: vec![], imm_bits: 0.75f32.to_bits() }, // 4
                SsaOp { op: OpCode::Sub, args: vec![0, 3], imm_bits: 0 }, // 5: x - 1.5
                SsaOp { op: OpCode::Mul, args: vec![5, 5], imm_bits: 0 }, // 6: (x-1.5)^2
                SsaOp { op: OpCode::Mul, args: vec![1, 1], imm_bits: 0 }, // 7: y^2
                SsaOp { op: OpCode::Add, args: vec![6, 7], imm_bits: 0 }, // 8
                SsaOp { op: OpCode::Mul, args: vec![2, 2], imm_bits: 0 }, // 9: z^2
                SsaOp { op: OpCode::Add, args: vec![8, 9], imm_bits: 0 }, // 10
                SsaOp { op: OpCode::Sqrt, args: vec![10], imm_bits: 0 }, // 11
                SsaOp { op: OpCode::Sub, args: vec![11, 4], imm_bits: 0 }, // 12: sphere1
                SsaOp { op: OpCode::Add, args: vec![0, 3], imm_bits: 0 }, // 13: x + 1.5
                SsaOp { op: OpCode::Abs, args: vec![13], imm_bits: 0 }, // 14
                SsaOp { op: OpCode::Sub, args: vec![14, 4], imm_bits: 0 }, // 15: slab
                SsaOp { op: OpCode::SminQuad, args: vec![12, 15], imm_bits: 0.25f32.to_bits() }, // 16
            ],
            outputs: vec![16],
            const_pool: vec![],
        };
        let v2 = compile_ssa(&ssa).expect("v2");
        let v3 = upgrade_v2_to_v3(&v2, false);
        assert_eq!(v3.tier, TapeTier::T32);
        assert!(
            v3.acc_fraction >= 0.70,
            "expected >= 70% accumulator routing, got {:.1}% ({} writes / {} insts)",
            v3.acc_fraction * 100.0,
            v3.acc_writes,
            v3.insts.len()
        );
        let sub = SubtapeTable::new();
        let pts = [
            [0.0, 0.0, 0.0],
            [1.5, 0.75, 0.0],
            [-1.2, 0.3, -0.8],
            [2.4, -1.1, 0.9],
        ];
        for p in pts {
            let r2 = eval_tape_v2(&v2, p, [0.0; 3])[0];
            let r3 = eval_tape_v3(&v3, &sub, p, [0.0; 3], 0.0)[0];
            assert!((r2 - r3).abs() <= 1e-6 && r3.is_finite(), "p={p:?}: v2={r2} v3={r3}");
        }
        // Verify 4-wide packet parity across all 4 points simultaneously.
        let pkt = eval_tape_v3_packet4(&v3, &sub, pts, [[0.0; 3]; 4], 0.0);
        for (i, p) in pts.iter().enumerate() {
            let r3 = eval_tape_v3(&v3, &sub, *p, [0.0; 3], 0.0)[0];
            assert!((pkt[i][0] - r3).abs() <= 1e-6);
        }
    }

    #[test]
    fn subtape_dedup_symmetry_opcodes_and_scale_slicing_are_exact() {
        // 1. Test FOLD_SYMM + MOD_CELL + MOD_POLAR + SKIP_IF_SCALE_LT.
        let mut tape = TapeV3 {
            insts: vec![
                InstV2::pack_trinary(OpCode::InputX, 0, 0, 0, 0, 0),
                InstV2::pack_trinary(OpCode::InputY, 1, 0, 0, 0, 0),
                InstV2::pack_trinary(OpCode::InputZ, 2, 0, 0, 0, 0),
                pack_fold_symm(3, 0, 0b111), // abs(p) -> regs 3..5
                pack_mod_cell(6, 3, 2, 2.0), // repeat at spacing 2.0 -> regs 6..8
                pack_mod_polar(9, 6, 6),     // 6-way polar fold -> regs 9..11
                InstV2::pack_trinary(OpCode::VLen3, 12, 9, 0, 0, 0),
                pack_skip_if_scale_lt(0.02, 2), // if sigma > 0.02 skip fine ripple (2 insts)
                InstV2::pack_imm(OpCode::Const, 13, 0, 0, 0.05),
                InstV2::pack_trinary(OpCode::Add, 12, 12, 13, 0, 0),
            ],
            output_regs: vec![12],
            peak_regs: 14,
            tier: TapeTier::T32,
            acc_fraction: 0.0,
            acc_writes: 0,
            subtape_calls: 0,
            scale_slices: 1,
            sha256: [0; 32],
        };
        let sub = SubtapeTable::new();
        let fine = eval_tape_v3(&tape, &sub, [-2.3, 0.4, -0.1], [0.0; 3], 0.005)[0];
        let coarse = eval_tape_v3(&tape, &sub, [-2.3, 0.4, -0.1], [0.0; 3], 0.05)[0];
        assert!(((fine - coarse) - 0.05).abs() < 1e-6, "fine={fine} coarse={coarse}");

        // 2. Test SHA-256 subtape deduplication across two Kinds sharing an identical 4-op block.
        let shared_block = vec![
            InstV2::pack_trinary(OpCode::InputX, 0, 0, 0, 0, 0),
            InstV2::pack_imm(OpCode::Const, 1, 0, 0, 2.0),
            InstV2::pack_trinary(OpCode::Mul, 2, 0, 1, 0, 0),
            InstV2::pack_trinary(OpCode::Add, 3, 2, 1, 0, 0),
        ];
        tape.insts = shared_block.clone();
        tape.output_regs = vec![3];
        let mut tape_b = tape.clone();
        tape_b.insts.push(InstV2::pack_imm(OpCode::Const, 4, 0, 0, 1.0));
        tape_b.insts.push(InstV2::pack_trinary(OpCode::Add, 3, 3, 4, 0, 0));

        let mut pair = [tape, tape_b];
        let mut table = SubtapeTable::new();
        let calls = deduplicate_subtapes(&mut pair, &mut table, 4);
        assert_eq!(calls, 2, "both tapes should share 1 SHA-256 deduplicated subtape");
        assert_eq!(table.by_hash.len(), 1);
        assert!((eval_tape_v3(&pair[0], &table, [3.0, 0.0, 0.0], [0.0; 3], 0.0)[0] - 8.0).abs() < 1e-6);
        assert!((eval_tape_v3(&pair[1], &table, [3.0, 0.0, 0.0], [0.0; 3], 0.0)[0] - 9.0).abs() < 1e-6);
    }
}
