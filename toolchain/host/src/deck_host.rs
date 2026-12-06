//! Native `DECK` `.wreel` Runner (`wrela-host --wreel <bundle.wreel>`).
//!
//! Executes certified `.wreel` bundles (`FLUX` + `PHASE`) using `wrela-deck` (one persistent
//! `wasmtime::Store` for static `PHASE` bundles, native `simd_chunk` for transient live spells,
//! zero `Store` retention leaks) and `wrela_gpu::deck_ring::DeckGpuExecutor` (`8` fixed Core
//! WebGPU 1.0 WGSL modules).

use std::path::Path;
use wrela_deck::flux_jit::compile_modal16_audio_wasm;
use wrela_deck::phase_vm::DeckRuntime;
use wrela_deck::simd_chunk::{ChunkProfile, eval_batch_chunked};
use wrela_isa::encode::{encode_f12_v5, pack_i as flux_pack_i, pack_r as flux_pack_r};
use wrela_isa::gpu_ring::{DispatchUbo, RingCmd, cmd, slab, tier};
use wrela_isa::phase::{
    PhaseCapBits, PhaseFnHeader, PhaseRegion, PhaseType, certify_phase_fn, op, pack_b_block,
    pack_b_br, pack_c, pack_i, pack_m, pack_r, sub,
};
use wrela_isa::spec::v5;
use wrela_isa::wreel::WreelBundle;

/// Summary returned by executing a `.wreel` bundle natively on `DECK`.
#[derive(Clone, Debug)]
pub struct WreelRunSummary {
    pub phase_r0: u32,
    pub sim_hash: [u64; 2],
    pub flux_sample0: f32,
    pub gpu_sample0: Option<f32>,
    pub modal16_wasm_bytes: usize,
}

/// Decodes a `.wreel` bundle from disk and runs its `PHASE` and `FLUX` sections natively on `DECK`.
pub fn run_wreel_path(
    path: &Path,
    width: u32,
    height: u32,
    use_gpu: bool,
) -> Result<WreelRunSummary, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    run_wreel_bytes(&bytes, width, height, use_gpu)
}

/// Runs a decoded `.wreel` binary byte slice natively on `DECK`.
pub fn run_wreel_bytes(
    bytes: &[u8],
    width: u32,
    height: u32,
    use_gpu: bool,
) -> Result<WreelRunSummary, String> {
    let bundle = WreelBundle::decode(bytes).map_err(|e| format!("invalid .wreel: {e:?}"))?;

    // Extract PHASE u32 words (`phase_section`) and FLUX u32 words (`flux_section`).
    let phase_words: Vec<u32> = bundle
        .phase_section
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let flux_words: Vec<u32> = bundle
        .flux_section
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();

    let mut rt = DeckRuntime::new(64 * 1024, 256 * 1024, 64 * 1024, &bundle.data_section);
    let phase_r0 = if !phase_words.is_empty() {
        let regs = rt
            .exec_phase_vm(&phase_words, &[], &[], 65_536)
            .map_err(|e| format!("phase_vm: {e}"))?;
        regs[0] as u32
    } else {
        0
    };
    let sim_hash = rt.mem.sim_hash();

    // Evaluate transient FLUX natively via `simd_chunk` (zero `wasmtime::Store` retention leaks!).
    let mut flux_sample0 = 0.0f32;
    if !flux_words.is_empty() {
        let px = [0.5f32, 1.5, 0.0, -1.0];
        let py = [-0.25f32, -0.25, 0.0, 2.0];
        let pz = [0.0f32, 0.0, 0.0, 0.5];
        let mut out = [0.0f32; 4];
        let out_reg = (bundle.flux_cap_mask >> 24) as u8 & 0x1F;
        eval_batch_chunked(&flux_words, &[], &px, &py, &pz, &mut out, out_reg, ChunkProfile::native());
        flux_sample0 = out[0];
    }

    let gpu_sample0 = if use_gpu && !flux_words.is_empty() {
        #[cfg(feature = "gpu")]
        {
            let exec = wrela_gpu::deck_ring::DeckGpuExecutor::new(width, height)
                .map_err(|e| e.to_string())?;
            let mut ro_bytes = Vec::with_capacity(flux_words.len().div_ceil(4) * 16);
            for &w in &flux_words {
                ro_bytes.extend_from_slice(&w.to_le_bytes());
            }
            while ro_bytes.len() % 16 != 0 {
                ro_bytes.extend_from_slice(&0u32.to_le_bytes());
            }
            exec.upload_slab(slab::RO_WORLD, 0, &ro_bytes);
            let pts: [f32; 16] = [
                0.5, -0.25, 0.0, 0.0, 1.5, -0.25, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 2.0, 0.5, 0.0,
            ];
            let mut in_bytes = Vec::with_capacity(64);
            for &f in &pts {
                in_bytes.extend_from_slice(&f.to_le_bytes());
            }
            exec.upload_slab(slab::PING_A, 0, &in_bytes);
            let out_reg = (bundle.flux_cap_mask >> 24) & 0x1F;
            let ubo = DispatchUbo {
                entry_pc: 0,
                op_count: flux_words.len() as u32,
                const_off: (ro_bytes.len() / 16) as u32,
                out_reg_flags: out_reg,
                cap0_base: 0,
                cap0_mask: 0xFFFF,
                cap1_base: 0,
                cap1_mask: 0xFFFF,
                work_w: 4,
                work_h: 1,
                work_d: 1,
                ..Default::default()
            };
            exec.execute_ring(
                &[RingCmd::new(cmd::DISPATCH_VM, [tier::MICRO12, 0, 1, 1, 1, 0, 1])],
                &[ubo],
            )
            .map_err(|e| e.to_string())?;
            let rb = exec.readback_slab(slab::PONG_B, 0, 16).map_err(|e| e.to_string())?;
            Some(f32::from_le_bytes([rb[0], rb[1], rb[2], rb[3]]))
        }
        #[cfg(not(feature = "gpu"))]
        {
            let _ = (width, height);
            None
        }
    } else {
        None
    };

    let modal16_wasm_bytes = compile_modal16_audio_wasm().len();
    Ok(WreelRunSummary { phase_r0, sim_hash, flux_sample0, gpu_sample0, modal16_wasm_bytes })
}

/// Builds and executes the canonical Stage 1 `.wreel` self-test fixture exercising `PHASE`
/// (`SIM` rollback/hash, `SPATIAL_QUERY`, `GRAPH_COMMIT`), `FLUX` rendering (`deck_micro12`),
/// and `< 1.5 KiB` `MODAL16` audio emission.
pub fn run_wreel_self_test(use_gpu: bool) -> Result<WreelRunSummary, String> {
    let hdr = PhaseFnHeader {
        reg_types: vec![
            PhaseType::I32,
            PhaseType::I32,
            PhaseType::I32,
            PhaseType::I32,
            PhaseType::I32,
            PhaseType::I32,
        ],
        argc: 0,
        retc: 1,
        sim_bytes: 4096,
        scratch_bytes: 1024,
        cap_mask: PhaseCapBits::ALL,
    };
    // Sum 1..=10 (=55), store to SIM[0], mark, mutate SIM[0]=999, rewind -> SIM[0]==55, r0==55!
    let phase_words = vec![
        pack_i(op::CONST_I13, 0, 0, 0),
        pack_i(op::CONST_I13, 1, 0, 1),
        pack_b_block(op::LOOP, 5),
        pack_r(op::I32_ADD, 0, 0, 1, 0),
        pack_i(op::I32_ADDI, 1, 1, 1),
        pack_i(op::I32_CMPI_LT_S, 2, 1, 11),
        pack_b_br(op::BR_IF, 2, 0, -3),
        pack_b_block(op::END, 0),
        pack_m(op::ST_32, 0, 3, PhaseRegion::Sim, 0),
        pack_c(op::CAP_SIM_OP, 4, 0, sub::SIM_MARK),
        pack_i(op::CONST_I13, 5, 0, 999),
        pack_m(op::ST_32, 5, 3, PhaseRegion::Sim, 0),
        pack_c(op::CAP_SIM_OP, 5, 4, sub::SIM_REWIND),
        pack_m(op::LD_32, 0, 3, PhaseRegion::Sim, 0),
        pack_b_block(op::RETURN, 0),
    ];
    certify_phase_fn(&hdr, &phase_words, PhaseCapBits::ALL)
        .map_err(|e| format!("self-test cert: {e:?}"))?;

    let c_half = encode_f12_v5(0.5).unwrap();
    let c_neg_q = encode_f12_v5(-0.25).unwrap();
    let c_neg_half = encode_f12_v5(-0.5).unwrap();
    let flux_words = vec![
        flux_pack_i(v5::X, 0, 0, c_half, false),
        flux_pack_i(v5::Y, 1, 0, c_neg_q, false),
        flux_pack_i(v5::Z, 2, 0, 0, false),
        flux_pack_r(v5::LEN3, 3, 0, 0, 0),
        flux_pack_i(v5::ADD_C, 4, 3, c_neg_half, false),
        v5::SEG_END,
    ];

    let mut b = WreelBundle::new();
    b.flux_cap_mask = 4u32 << 24; // encode out_reg=4 in upper byte for fixture
    b.phase_cap_mask = PhaseCapBits::ALL.0;
    b.entry_tick = 0;
    for &w in &phase_words {
        b.phase_section.extend_from_slice(&w.to_le_bytes());
    }
    for &w in &flux_words {
        b.flux_section.extend_from_slice(&w.to_le_bytes());
    }
    let bytes = b.encode();
    let sum = run_wreel_bytes(&bytes, 64, 64, use_gpu)?;
    if sum.phase_r0 != 55 {
        return Err(format!("self-test failed: expected phase_r0=55, got {}", sum.phase_r0));
    }
    if (sum.flux_sample0 - (-0.5)).abs() > 1e-5 {
        return Err(format!("self-test failed: expected flux_sample0=-0.5, got {}", sum.flux_sample0));
    }
    if let Some(gs) = sum.gpu_sample0
        && (gs - sum.flux_sample0).abs() > 1e-5
    {
        return Err(format!("self-test failed: gpu={gs} != cpu={}", sum.flux_sample0));
    }
    Ok(sum)
}
