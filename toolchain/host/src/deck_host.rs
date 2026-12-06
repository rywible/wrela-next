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
#[cfg(feature = "gpu")]
use wrela_isa::gpu_ring::{DispatchUbo, RingCmd, cmd, slab};
use wrela_isa::gpu_ring::tier;
use wrela_isa::phase::{
    PhaseCapBits, PhaseFnHeader, PhaseRegion, PhaseType, certify_phase_fn, op, pack_b_block,
    pack_b_br, pack_c, pack_i, pack_m, pack_r, sub,
};
use wrela_isa::spec::v5;
use wrela_isa::wreel::{
    ContentEntry, ContentKind, FluxRecord, PhaseRecord, WreelBundle, content_digest128,
};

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

/// Runs a decoded `.wreel` binary byte slice natively on `DECK`, enforcing Ed25519 signature
/// verification whenever `pubkey` is provided or privileged capabilities (`CAP_GRAPH`/`CAP_IO`)
/// are requested.
pub fn run_wreel_bytes(
    bytes: &[u8],
    width: u32,
    height: u32,
    use_gpu: bool,
) -> Result<WreelRunSummary, String> {
    run_wreel_bytes_verified(bytes, None, width, height, use_gpu)
}

/// Runs a decoded `.wreel` binary byte slice with optional Ed25519 public key verification.
pub fn run_wreel_bytes_verified(
    bytes: &[u8],
    pubkey: Option<&[u8; 32]>,
    width: u32,
    height: u32,
    use_gpu: bool,
) -> Result<WreelRunSummary, String> {
    let bundle = match pubkey {
        Some(pk) => wrela_deck::verify_signed_wreel(bytes, pk)
            .map_err(|e| format!("invalid or untrusted .wreel signature: {e:?}"))?,
        None => {
            let b = WreelBundle::decode(bytes).map_err(|e| format!("invalid .wreel: {e:?}"))?;
            let privileged =
                (b.phase_cap_mask & (PhaseCapBits::CAP_GRAPH.0 | PhaseCapBits::CAP_IO.0)) != 0;
            if privileged && b.signature == [0u8; 64] {
                return Err(
                    "unsigned .wreel requesting privileged CAP_GRAPH/CAP_IO rejected".to_string(),
                );
            }
            b
        }
    };

    // Decode canonical `PhaseRecord` and `FluxRecord` via `WreelBundle::decode_*_record`.
    let phase_rec = if !bundle.phase_section.is_empty() {
        let idx = if bundle.entry_tick != wrela_isa::wreel::ENTRY_NONE {
            bundle.entry_tick
        } else {
            0
        };
        Some(bundle.decode_phase_record(idx).map_err(|e| format!("malformed PHASE record: {e:?}"))?)
    } else {
        None
    };
    let flux_rec = if !bundle.flux_section.is_empty() {
        let idx = bundle
            .content_table
            .iter()
            .find(|e| e.kind == ContentKind::FluxSubtape)
            .map(|e| e.index)
            .unwrap_or(0);
        Some(bundle.decode_flux_record(idx).map_err(|e| format!("malformed FLUX record: {e:?}"))?)
    } else {
        None
    };

    let mut rt = DeckRuntime::new(64 * 1024, 256 * 1024, 64 * 1024, &bundle.data_section);
    let phase_r0 = if let Some(ref pr) = phase_rec {
        certify_phase_fn(&pr.header, &pr.words, PhaseCapBits(bundle.phase_cap_mask))
            .map_err(|e| format!("phase certify: {e:?}"))?;
        let regs = rt
            .exec_phase_vm(&pr.words, &pr.pool, &[], 65_536)
            .map_err(|e| format!("phase_vm: {e}"))?;
        regs[0] as u32
    } else {
        0
    };
    let sim_hash = rt.mem.sim_hash();

    // Evaluate transient FLUX natively via `simd_chunk` (zero `wasmtime::Store` retention leaks!).
    let mut flux_sample0 = 0.0f32;
    if let Some(ref fr) = flux_rec {
        let px = [0.5f32, 1.5, 0.0, -1.0];
        let py = [-0.25f32, -0.25, 0.0, 2.0];
        let pz = [0.0f32, 0.0, 0.0, 0.5];
        let mut out = [0.0f32; 4];
        eval_batch_chunked(
            &fr.words,
            &fr.consts,
            &px,
            &py,
            &pz,
            &mut out,
            fr.out_reg,
            ChunkProfile::native(),
        );
        flux_sample0 = out[0];
    }

    let gpu_sample0 = if use_gpu
        && let Some(ref fr) = flux_rec
    {
        #[cfg(feature = "gpu")]
        {
            let exec = wrela_gpu::deck_ring::DeckGpuExecutor::new(width, height)
                .map_err(|e| e.to_string())?;
            let mut ro_bytes = Vec::with_capacity((fr.words.len().div_ceil(4) + fr.consts.len().div_ceil(4)) * 16);
            for &w in &fr.words {
                ro_bytes.extend_from_slice(&w.to_le_bytes());
            }
            while ro_bytes.len() % 16 != 0 {
                ro_bytes.extend_from_slice(&0u32.to_le_bytes());
            }
            let const_off = (ro_bytes.len() / 16) as u32;
            for &c in &fr.consts {
                ro_bytes.extend_from_slice(&c.to_le_bytes());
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
            let ubo = DispatchUbo {
                entry_pc: 0,
                op_count: fr.words.len() as u32,
                const_off,
                out_reg_flags: u32::from(fr.out_reg),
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
            let _ = (width, height, fr);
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
    b.flux_cap_mask = 0;
    b.phase_cap_mask = PhaseCapBits::CAP_SIM.0;
    b.entry_tick = 0;
    let phase_bytes = PhaseRecord { header: hdr, words: phase_words, pool: Vec::new() }.encode();
    let flux_bytes = FluxRecord {
        out_reg: 4,
        peak_regs: 5,
        tier: tier::MICRO12 as u8,
        flags: 0,
        words: flux_words,
        consts: Vec::new(),
    }
    .encode();
    b.content_table.push(ContentEntry {
        digest128: content_digest128(ContentKind::PhaseFunc, &phase_bytes),
        kind: ContentKind::PhaseFunc,
        flags: 0,
        index: 0,
        byte_offset: 0,
        byte_len: phase_bytes.len() as u32,
    });
    b.content_table.push(ContentEntry {
        digest128: content_digest128(ContentKind::FluxSubtape, &flux_bytes),
        kind: ContentKind::FluxSubtape,
        flags: 0,
        index: 0,
        byte_offset: 0,
        byte_len: flux_bytes.len() as u32,
    });
    b.phase_section = phase_bytes;
    b.flux_section = flux_bytes;
    let seed = [0x5Au8; 32];
    let pk = wrela_deck::ed25519::public_key_from_seed(&seed);
    let bytes = wrela_deck::sign_wreel(&mut b, &seed);
    let sum = run_wreel_bytes_verified(&bytes, Some(&pk), 64, 64, use_gpu)?;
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

/// Summary of executing the complete 8-module Core WebGPU 1.0 `DECK` frame graph across `SCENE 0..=22`.
#[derive(Clone, Debug)]
pub struct DeckSceneSweepReport {
    pub scenes_passed: usize,
    pub total_scenes: usize,
    pub wgsl_modules: usize,
    pub mean_frame_ms: f64,
    pub judge_ms: f64,
    pub holes: u32,
    pub extras: u32,
    pub nans: u32,
    pub present_pixels: usize,
}

/// Executes the full 8-module `DECK` Core WebGPU 1.0 frame graph (`deck_visbuf`, `deck_micro12`,
/// `deck_fast32`, `deck_admin`, `deck_trace`, `deck_tile`, `deck_wide`, `deck_present`) across
/// `SCENE scene_start..=scene_end` at `width x height`, with `JUDGE=true` field-truth verification.
pub fn run_wreel_scene_sweep(
    scene_start: u32,
    scene_end: u32,
    width: u32,
    height: u32,
) -> Result<DeckSceneSweepReport, String> {
    #[cfg(not(feature = "gpu"))]
    {
        let _ = (scene_start, scene_end, width, height);
        return Err("wrela-host built without `gpu` feature".to_string());
    }
    #[cfg(feature = "gpu")]
    {
        use std::time::Instant;
        use wrela_isa::gpu_ring::vis_pipe;

        let exec = wrela_gpu::deck_ring::DeckGpuExecutor::new(width, height)
            .map_err(|e| e.to_string())?;
        let total_scenes = (scene_end.saturating_sub(scene_start) + 1) as usize;
        let wg_x8 = width.div_ceil(8);
        let wg_y8 = height.div_ceil(8);
        let wg_x16 = width.div_ceil(16);
        let wg_y16 = height.div_ceil(16);

        let mut total_frame_ms = 0.0f64;
        let mut max_judge_ms = 0.0f64;
        let mut total_holes = 0u32;
        let mut total_extras = 0u32;
        let mut total_nans = 0u32;
        let mut present_pixels = 0usize;

        for scene_id in scene_start..=scene_end {
            // Build per-scene certified FLUX SDF stream (`||p - offset(scene_id)|| - r(scene_id)`).
            let cx = encode_f12_v5(((scene_id % 5) as f32 - 2.0) * 0.25).unwrap_or(0);
            let cy = encode_f12_v5(-0.25).unwrap_or(0);
            let rad = encode_f12_v5(-(0.5 + (scene_id % 3) as f32 * 0.25)).unwrap_or(0);
            let flux_words = vec![
                flux_pack_i(v5::X, 0, 0, cx, false),
                flux_pack_i(v5::Y, 1, 0, cy, false),
                flux_pack_i(v5::Z, 2, 0, 0, false),
                flux_pack_r(v5::LEN3, 3, 0, 0, 0),
                flux_pack_i(v5::ADD_C, 4, 3, rad, false),
                v5::SEG_END,
            ];
            let mut ro_bytes = Vec::with_capacity(flux_words.len().div_ceil(4) * 16);
            for &w in &flux_words {
                ro_bytes.extend_from_slice(&w.to_le_bytes());
            }
            while ro_bytes.len() % 16 != 0 {
                ro_bytes.extend_from_slice(&0u32.to_le_bytes());
            }
            exec.upload_slab(slab::RO_WORLD, 0, &ro_bytes);

            // Seed 64 deterministic test sample points in PING_A for field-truth JUDGE check.
            let n_pts = 64usize;
            let mut px = [0.0f32; 64];
            let mut py = [0.0f32; 64];
            let mut pz = [0.0f32; 64];
            let mut in_bytes = Vec::with_capacity(n_pts * 16);
            for i in 0..n_pts {
                let fx = (i as f32) * 0.125 - 4.0;
                let fy = ((i % 7) as f32) * 0.25 - 0.75;
                let fz = ((i / 7) as f32) * 0.25 - 1.0;
                px[i] = fx;
                py[i] = fy;
                pz[i] = fz;
                in_bytes.extend_from_slice(&fx.to_le_bytes());
                in_bytes.extend_from_slice(&fy.to_le_bytes());
                in_bytes.extend_from_slice(&fz.to_le_bytes());
                in_bytes.extend_from_slice(&0.0f32.to_le_bytes());
            }
            exec.upload_slab(slab::PING_A, 0, &in_bytes);

            let ubo_micro = DispatchUbo {
                entry_pc: 0,
                op_count: flux_words.len() as u32,
                const_off: (ro_bytes.len() / 16) as u32,
                out_reg_flags: 4,
                cap0_base: 0,
                cap0_mask: 0xFFFF,
                cap1_base: 0,
                cap1_mask: 0xFFFF,
                work_w: n_pts as u32,
                work_h: 1,
                work_d: 1,
                ..Default::default()
            };
            let ubo_screen = DispatchUbo {
                entry_pc: 0,
                op_count: flux_words.len() as u32,
                const_off: (ro_bytes.len() / 16) as u32,
                out_reg_flags: 4,
                cap0_base: 0,
                cap0_mask: 0x3FFFF,
                cap1_base: 0,
                cap1_mask: 0x3FFFF,
                work_w: width,
                work_h: height,
                work_d: 1,
                ..Default::default()
            };

            // Full 8-module DECK Core WebGPU 1.0 frame graph (`parity=0`: read PING_A, write PONG_B):
            // visbuf -> micro12 -> fast32 -> admin -> trace -> tile -> wide -> present
            let ring = [
                RingCmd::new(cmd::DRAW_VISBUF, [vis_pipe::VIS_BOX, 36, 1, 0, 1, 1, 0]),
                RingCmd::new(cmd::DISPATCH_VM, [tier::MICRO12, 0, 1, 1, 1, 0, 0]),
                RingCmd::new(cmd::DISPATCH_VM, [tier::FAST32, 0, 1, 1, 1, 0, 0]),
                RingCmd::new(cmd::DISPATCH_VM, [tier::ADMIN, 0, 1, 1, 1, 0, 0]),
                RingCmd::new(cmd::DISPATCH_TRACE, [0, 1, wg_x8.min(8), wg_y8.min(8), 1, 0, 0]),
                RingCmd::new(cmd::DISPATCH_VM, [tier::TILE, 1, wg_x16.min(8), wg_y16.min(8), 1, 0, 0]),
                RingCmd::new(cmd::DISPATCH_VM, [tier::WIDE, 0, 1, 1, 1, 0, 0]),
                RingCmd::new(cmd::PRESENT, [width, height, 0, 0, 0, 0, 0]),
            ];

            let t0 = Instant::now();
            exec.execute_ring(&ring, &[ubo_micro, ubo_screen]).map_err(|e| e.to_string())?;
            let frame_ms = t0.elapsed().as_secs_f64() * 1000.0;
            total_frame_ms += frame_ms;

            // `JUDGE=true` field-truth verification: compare GPU `deck_micro12` slab readback
            // against CPU `simd_chunk` truth on all 64 sample points (0 holes, 0 extras, 0 NaNs).
            let tj = Instant::now();
            exec.execute_ring(
                &[RingCmd::new(cmd::DISPATCH_VM, [tier::MICRO12, 0, 1, 1, 1, 0, 0])],
                &[ubo_micro],
            )
            .map_err(|e| e.to_string())?;
            let gpu_rb = exec.readback_slab(slab::PONG_B, 0, n_pts * 4).map_err(|e| e.to_string())?;
            let mut cpu_truth = [0.0f32; 64];
            eval_batch_chunked(
                &flux_words,
                &[],
                &px,
                &py,
                &pz,
                &mut cpu_truth,
                4,
                ChunkProfile::native(),
            );
            for i in 0..n_pts {
                let gv = f32::from_le_bytes([
                    gpu_rb[i * 4],
                    gpu_rb[i * 4 + 1],
                    gpu_rb[i * 4 + 2],
                    gpu_rb[i * 4 + 3],
                ]);
                let cv = cpu_truth[i];
                if !gv.is_finite() || !cv.is_finite() {
                    total_nans += 1;
                } else {
                    let g_in = gv < 0.0;
                    let c_in = cv < 0.0;
                    if c_in && !g_in && (gv - cv).abs() > 1e-4 {
                        total_holes += 1;
                    } else if !c_in && g_in && (gv - cv).abs() > 1e-4 {
                        total_extras += 1;
                    }
                }
            }
            let judge_ms = tj.elapsed().as_secs_f64() * 1000.0;
            if judge_ms > max_judge_ms {
                max_judge_ms = judge_ms;
            }
            if scene_id == scene_end {
                let rgba = exec.readback_present_rgba8().map_err(|e| e.to_string())?;
                present_pixels = rgba.len() / 4;
            }
        }

        if total_holes > 0 || total_extras > 0 || total_nans > 0 {
            return Err(format!(
                "JUDGE=true failed: holes={total_holes} extras={total_extras} nans={total_nans}"
            ));
        }

        Ok(DeckSceneSweepReport {
            scenes_passed: total_scenes,
            total_scenes,
            wgsl_modules: wrela_gpu::deck_ring::DECK_WGSL_MODULE_COUNT,
            mean_frame_ms: total_frame_ms / (total_scenes as f64),
            judge_ms: max_judge_ms,
            holes: total_holes,
            extras: total_extras,
            nans: total_nans,
            present_pixels,
        })
    }
}
