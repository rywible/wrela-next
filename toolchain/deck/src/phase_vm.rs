//! Compact `#![no_std]` `PHASE` Register VM (`<= 4.5 KiB` compiled WASM, `[u128; 64]` register file).
//!
//! Serves cold/ephemeral `PHASE` functions, frame-0 async-compile warming (`> 4 KiB` Chrome limit),
//! and strict CSP environments with bit-exact parity against `phase_jit`, `eval_phase_ref`, and
//! Lean 4 `deck-oracle`.

use alloc::vec::Vec;
use wrela_isa::phase::{
    DecodedPhase, MAX_PHASE_REGS, PhaseFormat, PhaseMemory, PhaseRegion, decode_phase_word,
    eval_phase_ref, op, sub,
};

use crate::graph::FrameGraphBuilder;
use crate::spatial::SpatialIndex;

/// Host runtime context available to `PHASE` Ring 1 domain ops (`CAP_SIM`, `CAP_FLUX`,
/// `CAP_GRAPH`, `CAP_SPATIAL`, `CAP_IO`).
pub struct DeckRuntime {
    pub mem: PhaseMemory,
    pub spatial: SpatialIndex,
    pub graph: FrameGraphBuilder,
    pub clock_ns: u64,
    pub last_flux_eval: f32,
    pub spatial_hits: Vec<u32>,
}

impl DeckRuntime {
    pub fn new(scratch_sz: usize, sim_sz: usize, persist_sz: usize, data: &[u8]) -> Self {
        Self {
            mem: PhaseMemory::new(scratch_sz, sim_sz, persist_sz, data),
            spatial: SpatialIndex::new(),
            graph: FrameGraphBuilder::new(),
            clock_ns: 0,
            last_flux_eval: 0.0,
            spatial_hits: Vec::new(),
        }
    }

    /// Executes a certified `PHASE` function on the `[u128; 64]` register file interpreter,
    /// handling Ring 0 + Ring 1 domain ops (`CAP_SIM_OP`, `CAP_FLUX_OP`, `CAP_GRAPH_SPATIAL_OP`,
    /// `CAP_IO_OP`) with bit-exact `eval_phase_ref` semantics.
    pub fn exec_phase_vm(
        &mut self,
        words: &[u32],
        pool: &[u128],
        init_regs: &[u128],
        max_steps: usize,
    ) -> Result<[u128; MAX_PHASE_REGS], &'static str> {
        // Fast path: if no domain Ring 1 `GRAPH`/`SPATIAL`/`IO`/`FLUX` ops are present, delegate
        // directly to single-source `wrela_isa::phase::eval_phase_ref`.
        let has_host_domain = words.iter().any(|&w| {
            let c = (w & 0x7F) as u8;
            matches!(c, op::CAP_FLUX_OP | op::CAP_GRAPH_SPATIAL_OP | op::CAP_IO_OP)
        });
        if !has_host_domain {
            return eval_phase_ref(words, pool, &mut self.mem, init_regs, max_steps);
        }

        let mut regs = [0u128; MAX_PHASE_REGS];
        for (i, &v) in init_regs.iter().take(MAX_PHASE_REGS).enumerate() {
            regs[i] = v;
        }
        let mut pc = 0usize;
        let mut steps = 0usize;
        let n = words.len();
        while pc < n {
            if steps >= max_steps {
                return Err("phase_vm: step limit");
            }
            steps += 1;
            let w0 = words[pc];
            let code = (w0 & 0x7F) as u8;
            let is_ext = PhaseFormat::of_code(code) == PhaseFormat::E;
            let dec = if is_ext {
                decode_phase_word(w0, words.get(pc + 1).copied()).ok_or("phase_vm: bad ext")?
            } else {
                decode_phase_word(w0, None).ok_or("phase_vm: bad word")?
            };
            let next_pc = pc + if is_ext { 2 } else { 1 };
            match dec {
                DecodedPhase::C { code: op::CAP_GRAPH_SPATIAL_OP, rd, arg_base, sym_or_sub } => {
                    let ab = arg_base as usize;
                    match sym_or_sub {
                        sub::GRAPH_BEGIN => {
                            self.graph.begin();
                            regs[rd as usize] = 0;
                        }
                        sub::GRAPH_COMMIT => {
                            let ring = self.graph.commit();
                            regs[rd as usize] = ring.len() as u128;
                        }
                        sub::SPATIAL_UPDATE => {
                            let id = regs[ab] as u32;
                            let mask = regs[(ab + 1) & 63] as u32;
                            let lx = f32::from_bits(regs[(ab + 2) & 63] as u32);
                            let ly = f32::from_bits(regs[(ab + 3) & 63] as u32);
                            let lz = f32::from_bits(regs[(ab + 4) & 63] as u32);
                            let hx = f32::from_bits(regs[(ab + 5) & 63] as u32);
                            let hy = f32::from_bits(regs[(ab + 6) & 63] as u32);
                            let hz = f32::from_bits(regs[(ab + 7) & 63] as u32);
                            self.spatial.update(id, mask, [lx, ly, lz], [hx, hy, hz]);
                            regs[rd as usize] = self.spatial.len() as u128;
                        }
                        sub::SPATIAL_QUERY | sub::SPATIAL_QUERY_MASK => {
                            let mask = if sym_or_sub == sub::SPATIAL_QUERY_MASK {
                                regs[ab] as u32
                            } else {
                                0
                            };
                            let lx = f32::from_bits(regs[(ab + 1) & 63] as u32);
                            let ly = f32::from_bits(regs[(ab + 2) & 63] as u32);
                            let lz = f32::from_bits(regs[(ab + 3) & 63] as u32);
                            let hx = f32::from_bits(regs[(ab + 4) & 63] as u32);
                            let hy = f32::from_bits(regs[(ab + 5) & 63] as u32);
                            let hz = f32::from_bits(regs[(ab + 6) & 63] as u32);
                            self.spatial.query_mask([lx, ly, lz], [hx, hy, hz], mask, &mut self.spatial_hits);
                            // Write matching IDs to SCRATCH starting at 0 for caller consumption.
                            for (i, &hid) in self.spatial_hits.iter().enumerate() {
                                self.mem.store_bytes(
                                    PhaseRegion::Scratch,
                                    0,
                                    (i * 4) as u32,
                                    &hid.to_le_bytes(),
                                );
                            }
                            regs[rd as usize] = self.spatial_hits.len() as u128;
                        }
                        _ => {}
                    }
                    pc = next_pc;
                }
                DecodedPhase::C { code: op::CAP_IO_OP, rd, sym_or_sub, .. } => {
                    if sym_or_sub == sub::CLOCK_NS {
                        regs[rd as usize] = self.clock_ns as u128;
                    }
                    pc = next_pc;
                }
                DecodedPhase::BBlock { code: op::RETURN, .. } => break,
                _ => {
                    // Execute single non-domain instruction via `eval_phase_ref` slice.
                    let slice = if is_ext { &words[pc..pc + 2] } else { &words[pc..pc + 1] };
                    // Only non-branch ops fall here safely; branches execute directly:
                    match dec {
                        DecodedPhase::BBlock { code: op::ELSE, rel_end } => {
                            pc = pc + rel_end as usize + 1;
                        }
                        DecodedPhase::BIf { r_cond, rel_target } => {
                            if (regs[r_cond as usize] as u32) != 0 {
                                pc = next_pc;
                            } else {
                                pc = pc + rel_target as usize + 1;
                            }
                        }
                        DecodedPhase::BBr { code, r_cond, signed_rel, .. } => {
                            let take = match code {
                                op::BR => true,
                                op::BR_IF => (regs[r_cond as usize] as u32) != 0,
                                op::BR_IF_Z => (regs[r_cond as usize] as u32) == 0,
                                _ => false,
                            };
                            if take {
                                pc = (pc as isize + signed_rel as isize) as usize;
                            } else {
                                pc = next_pc;
                            }
                        }
                        _ => {
                            regs = eval_phase_ref(slice, pool, &mut self.mem, &regs, 4)?;
                            pc = next_pc;
                        }
                    }
                }
            }
        }
        Ok(regs)
    }
}
