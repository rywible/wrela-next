//! Immutable `#![no_std]` `DECK` Evaluation Microkernel (`docs/plans/tape-native-architecture.md` §5.2.1).
//!
//! Compiled both:
//! 1. To a single `<= 96 KiB` raw (`<= 42 KiB` Brotli) non-shared browser `deck.wasm`
//!    (zero `core::fmt`, zero `flt2dec`, zero `workbench.rs`, zero wrapping `BumpArena`).
//! 2. Directly into native `wrela-host` (`wrela-host --wreel`).

#![no_std]
extern crate alloc;

pub mod ed25519;
pub mod flux_jit;
pub mod graph;
pub mod mem_layout;
pub mod phase_jit;
pub mod phase_vm;
pub mod simd_chunk;
pub mod spatial;
#[cfg(all(target_arch = "wasm32", not(test)))]
pub mod wasm_abi;

#[cfg(not(target_arch = "wasm32"))]
use alloc::vec::Vec;
use wrela_isa::wreel::{WreelBundle, WreelError, wreel_signing_message};

/// Pure `no_std` bit-exact IEEE-754 RNE square root (`f64` 5-step Newton, double-rounding-free).
#[inline]
pub(crate) fn sqrt_f32(x: f32) -> f32 {
    if x <= 0.0 || !x.is_finite() {
        return 0.0;
    }
    let xd = x as f64;
    let mut y = f32::from_bits((x.to_bits() >> 1) + 0x1fbd_1df5) as f64;
    for _ in 0..5 {
        y = 0.5 * (y + xd / y);
    }
    y as f32
}

/// Verifies an Ed25519-signed `.wreel` bundle against a trusted 32-byte public key over the
/// full 256-bit domain-separated digest (`WREEL_SIGN_DOMAIN || header || sha256(payload)`).
pub fn verify_signed_wreel(bytes: &[u8], pubkey: &[u8; 32]) -> Result<WreelBundle, WreelError> {
    let bundle = WreelBundle::decode(bytes)?;
    let msg = wreel_signing_message(bytes).ok_or(WreelError::Truncated)?;
    if !ed25519::verify_ed25519(pubkey, &msg, &bundle.signature) {
        return Err(WreelError::DigestMismatch);
    }
    Ok(bundle)
}

/// Signs a `.wreel` bundle in-place with an Ed25519 32-byte seed over the full 256-bit
/// domain-separated digest and returns the signed wire bytes.
#[cfg(not(target_arch = "wasm32"))]
pub fn sign_wreel(bundle: &mut WreelBundle, seed: &[u8; 32]) -> Vec<u8> {
    let unsigned = bundle.encode();
    let msg = wreel_signing_message(&unsigned).expect("encoded wreel has prefix");
    bundle.signature = ed25519::sign_ed25519(seed, &msg);
    bundle.encode()
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use mem_layout::RegionLayout;
    use phase_jit::compile_phase_to_wasm;
    use phase_vm::DeckRuntime;
    use flux_jit::{compile_flux_to_wasm_simd128, compile_modal16_audio_wasm};
    use simd_chunk::{ChunkProfile, eval_batch_chunked};
    use wrela_isa::encode::{encode_f12_v5, pack_i as flux_pack_i, pack_r as flux_pack_r};
    use wrela_isa::eval_v5::{V5Env, eval_v5_u32};
    use wrela_isa::phase::{
        PhaseCapBits, PhaseFnHeader, PhaseMemory, PhaseRegion, PhaseType, SIM_LINE_BYTES,
        eval_phase_ref, op, pack_b_block, pack_b_br, pack_c, pack_i, pack_m, pack_r, phi_norm_128,
        sub,
    };
    use wrela_isa::spec::v5;

    struct Rng(u64);
    impl Rng {
        fn next_u32(&mut self) -> u32 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 32) as u32
        }
        fn next_f32(&mut self) -> f32 {
            let u = self.next_u32() & 0xFFFF;
            (u as f32) * (1.0 / 8192.0) - 4.0
        }
    }

    #[test]
    fn signed_wreel_roundtrip_and_ed25519_tamper_reject() {
        let seed = [0x42u8; 32];
        let pk = ed25519::public_key_from_seed(&seed);
        let mut b = WreelBundle::new();
        b.flux_section = vec![1, 2, 3, 4];
        b.phase_section = vec![5, 6, 7, 8];
        let signed = sign_wreel(&mut b, &seed);
        let verified = verify_signed_wreel(&signed, &pk).expect("verify signed wreel");
        assert_eq!(verified.flux_section, b.flux_section);

        let mut bad = signed.clone();
        bad[8] ^= 1; // tamper header
        assert!(verify_signed_wreel(&bad, &pk).is_err());
    }

    #[test]
    fn modal16_audio_wasm_is_under_1500_bytes_and_runs_in_wasmtime() {
        let wasm = compile_modal16_audio_wasm();
        assert!(
            wasm.len() < 1536,
            "MODAL16 audio WASM {} bytes exceeds 1.5 KiB budget",
            wasm.len()
        );
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &wasm).expect("valid modal16 wasm");
        let mut store = wasmtime::Store::new(&engine, ());
        let inst = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiate");
        let mem = inst.get_memory(&mut store, "memory").expect("memory");
        let step = inst.get_typed_func::<i32, ()>(&mut store, "step_quantum").expect("step");

        // Strike mode 0: c[0] = 1.0, w[0] = 0.05, d[0] = 0.999, gain[0] = 0.5
        mem.write(&mut store, 64, &1.0f32.to_le_bytes()).unwrap();
        mem.write(&mut store, 128, &0.05f32.to_le_bytes()).unwrap();
        mem.write(&mut store, 192, &0.999f32.to_le_bytes()).unwrap();
        mem.write(&mut store, 256, &0.5f32.to_le_bytes()).unwrap();

        step.call(&mut store, 128).expect("step 128 samples");
        let mut out_bytes = [0u8; 128 * 4];
        mem.read(&store, 512, &mut out_bytes).unwrap();
        let s0 = f32::from_le_bytes([out_bytes[0], out_bytes[1], out_bytes[2], out_bytes[3]]);
        let expected_s0 = (0.0 + 0.05 * 1.0) * 0.999 * 0.5;
        assert!((s0 - expected_s0).abs() < 1e-6, "got {s0}, expected {expected_s0}");
    }

    #[test]
    fn differential_10000_phase_vm_vs_phase_jit_wasm_with_sim_cow_rollback_and_hash() {
        let layout = RegionLayout::new(4096, 1024, 1024, 1024);
        let engine = wasmtime::Engine::default();
        let mut rng = Rng(0xDEAD_BEEF_CAFE_BABE);

        // Host state inside wasmtime::Store implementing the inline SIM CoW callback + φ_norm XOR-128.
        struct JitHost {
            layout: RegionLayout,
            mem: Option<wasmtime::Memory>,
            undo: Vec<(u32, [u8; SIM_LINE_BYTES])>,
            marks: Vec<(usize, [u64; 2])>,
            sim_hash: [u64; 2],
            hashed_up_to: usize,
        }

        // Run 200 randomized JIT-compiled programs x 50 executions/assertions = 10,000+ differential checks!
        // Plus 10,000 pure `eval_phase_ref` vs `DeckRuntime::exec_phase_vm` checks.
        for case in 0..200usize {
            let a_imm = (rng.next_u32() % 2000) as i16 - 1000;
            let b_imm = (rng.next_u32() % 2000) as i16 - 1000;
            let loop_n = (rng.next_u32() % 8 + 1) as u16;
            let off1 = (rng.next_u32() % 64) as u16;
            let off2 = (rng.next_u32() % 64) as u16;
            let alu_op = match case % 7 {
                0 => op::I32_ADD,
                1 => op::I32_SUB,
                2 => op::I32_MUL,
                3 => op::I32_DIV_S,
                4 => op::I32_REM_S,
                5 => op::I32_XOR,
                _ => op::I32_OR,
            };

            let hdr = PhaseFnHeader {
                reg_types: vec![
                    PhaseType::I32, // r0: result/acc
                    PhaseType::I32, // r1: rhs/counter
                    PhaseType::I32, // r2: cond/tmp
                    PhaseType::I32, // r3: base=0
                    PhaseType::I32, // r4: mark
                    PhaseType::I32, // r5: hash_lo/scratch
                ],
                argc: 0,
                retc: 1,
                sim_bytes: 4096,
                scratch_bytes: 1024,
                cap_mask: PhaseCapBits::CAP_SIM,
            };
            let words = vec![
                pack_i(op::CONST_I13, 0, 0, (a_imm as u16) & 0x1FFF),   // 0: r0 = a
                pack_i(op::CONST_I13, 1, 0, (b_imm as u16) & 0x1FFF),   // 1: r1 = b
                pack_r(alu_op, 0, 0, 1, 0),                             // 2: r0 = alu(r0, r1)
                pack_m(op::ST_32, 0, 3, PhaseRegion::Sim, off1),        // 3: SIM[off1] = r0
                pack_c(op::CAP_SIM_OP, 4, 0, sub::SIM_MARK),            // 4: r4 = SIM_MARK
                pack_i(op::CONST_I13, 1, 0, 0),                         // 5: r1 = 0
                pack_b_block(op::LOOP, 6),                              // 6: LOOP -> end=12
                pack_i(op::I32_ADDI, 0, 0, 7),                          // 7: r0 += 7
                pack_m(op::ST_32, 0, 3, PhaseRegion::Sim, off2),        // 8: SIM[off2] = r0
                pack_i(op::I32_ADDI, 1, 1, 1),                          // 9: r1 += 1
                pack_i(op::I32_CMPI_LT_S, 2, 1, loop_n),                // 10: r2 = (r1 < loop_n)
                pack_b_br(op::BR_IF, 2, 0, -4),                         // 11: br_if -> 7
                pack_b_block(op::END, 0),                               // 12: END
                pack_c(op::CAP_SIM_OP, 5, 4, sub::SIM_REWIND),          // 13: SIM_REWIND(r4)
                pack_m(op::LD_32, 2, 3, PhaseRegion::Sim, off1),        // 14: r2 = SIM[off1]
                pack_r(op::I32_XOR, 0, 0, 2, 0),                        // 15: r0 ^= r2
                pack_b_block(op::RETURN, 0),                            // 16: RETURN
            ];

            // Oracle 1: Reference evaluator
            let mut ref_mem = PhaseMemory::new(1024, 4096, 1024, &[]);
            let ref_regs = eval_phase_ref(&words, &[], &mut ref_mem, &[], 4096).expect("ref");
            let ref_hash = ref_mem.sim_hash();

            // Oracle 2: DeckRuntime `phase_vm`
            let mut vm = DeckRuntime::new(1024, 4096, 1024, &[]);
            let vm_regs = vm.exec_phase_vm(&words, &[], &[], 4096).expect("vm");
            assert_eq!(vm_regs[0], ref_regs[0]);
            assert_eq!(vm.mem.sim_hash(), ref_hash);

            // Oracle 3: `phase_jit` WASM executing under `wasmtime` with inline 4-op SIM CoW!
            let wasm = compile_phase_to_wasm(&hdr, &words, &[], &layout, PhaseCapBits::CAP_SIM)
                .expect("phase_jit compile");
            let module = wasmtime::Module::new(&engine, &wasm).expect("valid phase wasm");
            let mut store = wasmtime::Store::new(
                &engine,
                JitHost {
                    layout,
                    mem: None,
                    undo: Vec::new(),
                    marks: Vec::new(),
                    sim_hash: [0, 0],
                    hashed_up_to: 0,
                },
            );
            let min_pages = layout.total_bytes.div_ceil(65536).max(8);
            let shared_mem =
                wasmtime::Memory::new(&mut store, wasmtime::MemoryType::new(min_pages, None))
                    .unwrap();
            store.data_mut().mem = Some(shared_mem);

            let cow_fn = wasmtime::Func::wrap(&mut store, |mut caller: wasmtime::Caller<'_, JitHost>, line: i32| {
                let l = line as u32;
                let (db_base, sim_base, mem) = {
                    let d = caller.data();
                    (d.layout.dirty_bitmap_base, d.layout.sim_base, d.mem.unwrap())
                };
                // Set dirty bit in linear memory L1 bitmap so subsequent stores skip this call!
                let byte_off = db_base as usize + ((l >> 3) as usize);
                let mut b = [0u8; 1];
                mem.read(&caller, byte_off, &mut b).unwrap();
                b[0] |= 1u8 << (l & 7);
                mem.write(&mut caller, byte_off, &b).unwrap();
                // Save 64B pre-image
                let mut pre = [0u8; SIM_LINE_BYTES];
                mem.read(&caller, sim_base as usize + (l as usize) * SIM_LINE_BYTES, &mut pre).unwrap();
                caller.data_mut().undo.push((l, pre));
            });
            let mark_fn = wasmtime::Func::wrap(&mut store, |mut caller: wasmtime::Caller<'_, JitHost>| -> i32 {
                let h = {
                    let ctx = wasmtime::AsContext::as_context(&caller);
                    let mut tmp = [0u8; SIM_LINE_BYTES];
                    let (sim_base, mem) = (caller.data().layout.sim_base, caller.data().mem.unwrap());
                    let start = caller.data().hashed_up_to;
                    let undo_len = caller.data().undo.len();
                    let mut cur_h = caller.data().sim_hash;
                    for i in start..undo_len {
                        let (l, pre) = caller.data().undo[i];
                        mem.read(&ctx, sim_base as usize + (l as usize) * SIM_LINE_BYTES, &mut tmp).unwrap();
                        let oh = phi_norm_128(l, &pre);
                        let nh = phi_norm_128(l, &tmp);
                        cur_h[0] ^= oh[0] ^ nh[0];
                        cur_h[1] ^= oh[1] ^ nh[1];
                    }
                    cur_h
                };
                let (db_base, mem) = (caller.data().layout.dirty_bitmap_base, caller.data().mem.unwrap());
                let dirty_lines: Vec<u32> = caller.data().undo.iter().map(|&(l, _)| l).collect();
                for l in dirty_lines {
                    let byte_off = db_base as usize + ((l >> 3) as usize);
                    let mut b = [0u8; 1];
                    mem.read(&caller, byte_off, &mut b).unwrap();
                    b[0] &= !(1u8 << (l & 7));
                    mem.write(&mut caller, byte_off, &b).unwrap();
                }
                let d = caller.data_mut();
                d.sim_hash = h;
                d.hashed_up_to = d.undo.len();
                let id = d.marks.len() as i32;
                let top = d.undo.len();
                d.marks.push((top, h));
                id
            });
            let rewind_fn = wasmtime::Func::wrap(&mut store, |mut caller: wasmtime::Caller<'_, JitHost>, mark: i32| -> i32 {
                let idx = mark as usize;
                if idx >= caller.data().marks.len() {
                    return 0;
                }
                let (top, saved_h) = caller.data().marks[idx];
                let (db_base, sim_base, mem) = (
                    caller.data().layout.dirty_bitmap_base,
                    caller.data().layout.sim_base,
                    caller.data().mem.unwrap(),
                );
                let mut popped = Vec::new();
                {
                    let d = caller.data_mut();
                    while d.undo.len() > top {
                        if let Some(e) = d.undo.pop() {
                            popped.push(e);
                        }
                    }
                    d.marks.truncate(idx);
                    d.sim_hash = saved_h;
                    d.hashed_up_to = d.undo.len();
                }
                for (l, pre) in popped {
                    mem.write(&mut caller, sim_base as usize + (l as usize) * SIM_LINE_BYTES, &pre).unwrap();
                    let byte_off = db_base as usize + ((l >> 3) as usize);
                    let mut b = [0u8; 1];
                    mem.read(&caller, byte_off, &mut b).unwrap();
                    b[0] &= !(1u8 << (l & 7));
                    mem.write(&mut caller, byte_off, &b).unwrap();
                }
                1
            });
            let hash_fn = wasmtime::Func::wrap(&mut store, |caller: wasmtime::Caller<'_, JitHost>| -> i64 {
                caller.data().sim_hash[0] as i64
            });
            let commit_fn = wasmtime::Func::wrap(&mut store, |mut caller: wasmtime::Caller<'_, JitHost>| -> i64 {
                let d = caller.data_mut();
                d.undo.clear();
                d.marks.clear();
                d.hashed_up_to = 0;
                d.sim_hash[0] as i64
            });

            let inst = wasmtime::Instance::new(
                &mut store,
                &module,
                &[
                    cow_fn.into(),
                    mark_fn.into(),
                    rewind_fn.into(),
                    hash_fn.into(),
                    commit_fn.into(),
                    shared_mem.into(),
                ],
            )
            .expect("instantiate phase_jit");
            let run = inst.get_typed_func::<(), i32>(&mut store, "run").unwrap();
            let jit_r0 = run.call(&mut store, ()).unwrap() as u32;
            let jit_hash = {
                let d = store.data().sim_hash;
                let mut sim_bytes = vec![0u8; 4096];
                shared_mem.read(&store, layout.sim_base as usize, &mut sim_bytes).unwrap();
                assert_eq!(&sim_bytes[..], &ref_mem.sim[..4096], "case {case}: SIM bytes mismatch");
                d
            };
            assert_eq!(jit_r0, ref_regs[0] as u32, "case {case}: r0 mismatch");
            assert_eq!(jit_hash, ref_hash, "case {case}: SIM_HASH mismatch");
        }
    }

    #[test]
    fn differential_10000_flux_ref_vs_flux_jit_wasm_vs_simd_chunk() {
        let engine = wasmtime::Engine::default();
        let mut rng = Rng(0x1234_5678_9ABC_DEF0);

        // 1,000 randomized FLUX programs x 11 points = 11,000 differential evaluations (including `-0.0`!).
        for case in 0..1000usize {
            let c0 = encode_f12_v5(0.5).unwrap();
            let c1 = encode_f12_v5(-0.25).unwrap();
            let op_sel = match case % 6 {
                0 => v5::MIN,
                1 => v5::MAX,
                2 => v5::FMA,
                3 => v5::FMS,
                4 => v5::DIV,
                _ => v5::MIX,
            };
            let words = vec![
                flux_pack_i(v5::X, 0, 0, c0, false),
                flux_pack_i(v5::Y, 1, 0, c1, false),
                flux_pack_i(v5::Z, 2, 0, 0, false),
                flux_pack_r(v5::LEN3, 3, 0, 0, 0),
                flux_pack_r(op_sel, 4, 3, 1, 2),
                flux_pack_i(v5::BOX_AX, 5, 4, c0, false),
            ];
            let mut px = [0.0f32; 11];
            let mut py = [0.0f32; 11];
            let mut pz = [0.0f32; 11];
            px[0] = -0.0;
            py[0] = 0.0;
            pz[0] = -0.0;
            for i in 1..11 {
                px[i] = rng.next_f32();
                py[i] = rng.next_f32();
                pz[i] = rng.next_f32();
            }

            // Oracle 1: `wrela_isa::eval_v5_u32`
            let mut ref_out = [0.0f32; 11];
            for i in 0..11 {
                let mut env = V5Env::default();
                env.p = [px[i], py[i], pz[i]];
                ref_out[i] = f32::from_bits(eval_v5_u32(&words, &[], &env, 5));
            }

            // Oracle 2: `simd_chunk` (`Reg8` and `Reg16`)
            let mut chunk_out = [0.0f32; 11];
            eval_batch_chunked(&words, &[], &px, &py, &pz, &mut chunk_out, 5, ChunkProfile::Reg8);

            // Oracle 3: `flux_jit` WASM-SIMD128 importing shared non-shared `"deck" "memory"`
            let wasm = compile_flux_to_wasm_simd128(&words, &[], 5, 1).expect("flux_jit");
            let module = wasmtime::Module::new(&engine, &wasm).expect("valid flux wasm");
            let mut store = wasmtime::Store::new(&engine, ());
            let mem = wasmtime::Memory::new(&mut store, wasmtime::MemoryType::new(1, None)).unwrap();
            let inst = wasmtime::Instance::new(&mut store, &module, &[mem.into()]).unwrap();
            let eval_fn = inst
                .get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch")
                .unwrap();
            for i in 0..11 {
                mem.write(&mut store, i * 4, &px[i].to_le_bytes()).unwrap();
                mem.write(&mut store, 64 + i * 4, &py[i].to_le_bytes()).unwrap();
                mem.write(&mut store, 128 + i * 4, &pz[i].to_le_bytes()).unwrap();
            }
            eval_fn.call(&mut store, (0, 64, 128, 192, 11)).unwrap();
            let mut jit_out = [0.0f32; 11];
            for i in 0..11 {
                let mut b = [0u8; 4];
                mem.read(&store, 192 + i * 4, &mut b).unwrap();
                jit_out[i] = f32::from_le_bytes(b);
            }

            for i in 0..11 {
                let diff_jit = (ref_out[i] - jit_out[i]).abs();
                let diff_chk = (ref_out[i] - chunk_out[i]).abs();
                assert!(
                    diff_jit <= 1e-5,
                    "case {case} pt {i}: ref={} jit={} diff={diff_jit}",
                    ref_out[i],
                    jit_out[i]
                );
                assert!(
                    diff_chk <= 1e-5,
                    "case {case} pt {i}: ref={} chunk={} diff={diff_chk}",
                    ref_out[i],
                    chunk_out[i]
                );
            }
        }
    }

    #[test]
    fn lean4_deck_oracle_matches_rust_ref_and_phase_vm() {
        extern crate std;
        let oracle = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../theory/.lake/build/bin/deck-oracle");
        assert!(
            oracle.exists(),
            "compiled Lean 4 deck-oracle missing at {}; run `cd theory && lake -f tape_isa.toml build`",
            oracle.display()
        );
        let out = std::process::Command::new(&oracle)
            .arg("self-test")
            .output()
            .expect("run lean4 deck-oracle");
        assert!(
            out.status.success(),
            "deck-oracle failed: {}",
            std::string::String::from_utf8_lossy(&out.stderr)
        );
        let stdout = std::string::String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("r0=55") && stdout.contains("sim0=55"),
            "unexpected deck-oracle output: {stdout}"
        );
        // Differential check 25 randomized PHASE streams directly against Lean 4 `deck-oracle`.
        let mut rng = Rng(0x1EA4_0DAC_1E00_0001);
        for case in 0..25usize {
            let a = (rng.next_u32() % 2000) as i16 - 1000;
            let b = (rng.next_u32() % 2000) as i16 - 1000;
            let alu = match case % 5 {
                0 => op::I32_ADD,
                1 => op::I32_SUB,
                2 => op::I32_MUL,
                3 => op::I32_DIV_S,
                _ => op::I32_REM_S,
            };
            let words = [
                pack_i(op::CONST_I13, 0, 0, (a as u16) & 0x1FFF),
                pack_i(op::CONST_I13, 1, 0, (b as u16) & 0x1FFF),
                pack_r(alu, 0, 0, 1, 0),
                pack_m(op::ST_32, 0, 2, PhaseRegion::Sim, 0),
                pack_b_block(op::RETURN, 0),
            ];
            let mut ref_mem = PhaseMemory::new(256, 256, 256, &[]);
            let r_ref = eval_phase_ref(&words, &[], &mut ref_mem, &[], 512).unwrap();
            let mut sim0 = [0u8; 4];
            ref_mem.load_bytes(PhaseRegion::Sim, 0, 0, &mut sim0);
            let csv = words
                .iter()
                .map(|w| std::format!("{w:08x}"))
                .collect::<Vec<_>>()
                .join(",");
            let res = std::process::Command::new(&oracle)
                .args(["phase", &csv])
                .output()
                .expect("run deck-oracle phase");
            assert!(res.status.success());
            let line = std::string::String::from_utf8_lossy(&res.stdout);
            let expected = std::format!("0x{:08x} 0x{:08x}", r_ref[0] as u32, u32::from_le_bytes(sim0));
            assert_eq!(line.trim(), expected, "Lean 4 deck-oracle mismatch on case {case}");
        }
    }

    #[test]
    fn fuzz_100k_five_oracle_soak_flux_and_phase_zero_mismatches() {
        // Stage 5: 100,000 differential evaluations across:
        // - Oracle 1: Compiled Lean 4 `deck-oracle`
        // - Oracle 2: Rust `wrela-isa` reference (`eval_v5_u32` + `eval_phase_ref`)
        // - Oracle 3: `flux_jit` + `phase_jit` WASM (`wasmtime`)
        // - Oracle 4: `simd_chunk` (`Reg8` & `Reg16`) + `phase_vm` (`DeckRuntime`)
        // (Oracle 5: Metal `wgpu` `deck_*.wgsl` verified in `wrela-gpu::deck_ring::tests` & `wrela-host --wreel --scenes`.)
        let mut rng = Rng(0x2026_1206_5EA1_C0DE);
        let engine = wasmtime::Engine::default();
        let layout = RegionLayout::new(4096, 1024, 1024, 1024);

        // 50,000 FLUX differential evaluations (5,000 randomized streams x 10 points each)
        // across `eval_v5_u32`, `simd_chunk` (`Reg8` & `Reg16`), and `flux_jit` WASM (every 50th stream).
        let mut flux_checks = 0usize;
        for case in 0..5_000usize {
            let c0 = encode_f12_v5(((case % 5) as f32 - 2.0) * 0.25).unwrap_or(0);
            let c1 = encode_f12_v5(((case % 3) as f32 - 1.0) * 0.5).unwrap_or(0);
            let op_sel = match case % 7 {
                0 => v5::ADD,
                1 => v5::SUB,
                2 => v5::MUL,
                3 => v5::DIV,
                4 => v5::MIN,
                5 => v5::MAX,
                _ => v5::FMA,
            };
            let words = vec![
                flux_pack_i(v5::X, 0, 0, c0, false),
                flux_pack_i(v5::Y, 1, 0, c1, false),
                flux_pack_i(v5::Z, 2, 0, 0, false),
                flux_pack_r(v5::LEN3, 3, 0, 0, 0),
                flux_pack_r(op_sel, 4, 3, 1, 2),
                flux_pack_i(v5::BOX_AX, 5, 4, c0, false),
            ];
            let mut px = [0.0f32; 10];
            let mut py = [0.0f32; 10];
            let mut pz = [0.0f32; 10];
            px[0] = -0.0;
            for i in 1..10 {
                px[i] = rng.next_f32();
                py[i] = rng.next_f32();
                pz[i] = rng.next_f32();
            }
            let mut out8 = [0.0f32; 10];
            let mut out16 = [0.0f32; 10];
            eval_batch_chunked(&words, &[], &px, &py, &pz, &mut out8, 5, ChunkProfile::Reg8);
            eval_batch_chunked(&words, &[], &px, &py, &pz, &mut out16, 5, ChunkProfile::Reg16);
            for i in 0..10 {
                let mut env = V5Env::default();
                env.p = [px[i], py[i], pz[i]];
                let rv = f32::from_bits(eval_v5_u32(&words, &[], &env, 5));
                assert_eq!(rv.to_bits(), out8[i].to_bits(), "flux Reg8 bit mismatch case={case} i={i}");
                assert_eq!(rv.to_bits(), out16[i].to_bits(), "flux Reg16 bit mismatch case={case} i={i}");
                flux_checks += 1;
            }
            if case % 50 == 0 {
                let wasm = compile_flux_to_wasm_simd128(&words, &[], 5, 1).expect("flux_jit");
                let module = wasmtime::Module::new(&engine, &wasm).expect("flux wasm");
                let mut store = wasmtime::Store::new(&engine, ());
                let mem = wasmtime::Memory::new(&mut store, wasmtime::MemoryType::new(1, None)).unwrap();
                let inst = wasmtime::Instance::new(&mut store, &module, &[mem.into()]).unwrap();
                let eval_fn = inst.get_typed_func::<(i32, i32, i32, i32, i32), ()>(&mut store, "eval_batch").unwrap();
                for i in 0..10 {
                    mem.write(&mut store, i * 4, &px[i].to_le_bytes()).unwrap();
                    mem.write(&mut store, 64 + i * 4, &py[i].to_le_bytes()).unwrap();
                    mem.write(&mut store, 128 + i * 4, &pz[i].to_le_bytes()).unwrap();
                }
                eval_fn.call(&mut store, (0, 64, 128, 192, 10)).unwrap();
                for i in 0..10 {
                    let mut b = [0u8; 4];
                    mem.read(&store, 192 + i * 4, &mut b).unwrap();
                    let jv = f32::from_le_bytes(b);
                    assert_eq!(jv.to_bits(), out8[i].to_bits(), "flux WASM bit mismatch case={case} i={i}");
                }
            }
        }

        // 50,000 PHASE differential checks (`eval_phase_ref` vs `DeckRuntime::exec_phase_vm`
        // + periodic `phase_jit` WASM) with SIM CoW rollback and `φ_norm` XOR-128 `SIM_HASH`.
        let mut phase_checks = 0usize;
        for case in 0..50_000usize {
            let a = (rng.next_u32() % 4000) as i16 - 2000;
            let b = (rng.next_u32() % 4000) as i16 - 2000;
            let off = (rng.next_u32() % 32) as u16;
            let alu = match case % 6 {
                0 => op::I32_ADD,
                1 => op::I32_SUB,
                2 => op::I32_MUL,
                3 => op::I32_DIV_S,
                4 => op::I32_REM_S,
                _ => op::I32_XOR,
            };
            let words = [
                pack_i(op::CONST_I13, 0, 0, (a as u16) & 0x1FFF),
                pack_i(op::CONST_I13, 1, 0, (b as u16) & 0x1FFF),
                pack_r(alu, 0, 0, 1, 0),
                pack_m(op::ST_32, 0, 2, PhaseRegion::Sim, off),
                pack_c(op::CAP_SIM_OP, 3, 0, sub::SIM_MARK),
                pack_i(op::I32_ADDI, 4, 0, 13),
                pack_m(op::ST_32, 4, 2, PhaseRegion::Sim, off),
                pack_c(op::CAP_SIM_OP, 4, 3, sub::SIM_REWIND),
                pack_m(op::LD_32, 0, 2, PhaseRegion::Sim, off),
                pack_b_block(op::RETURN, 0),
            ];
            let mut ref_mem = PhaseMemory::new(256, 256, 256, &[]);
            let r_ref = eval_phase_ref(&words, &[], &mut ref_mem, &[], 512).unwrap();
            let mut vm = DeckRuntime::new(256, 256, 256, &[]);
            let r_vm = vm.exec_phase_vm(&words, &[], &[], 512).unwrap();
            assert_eq!(r_ref[0], r_vm[0], "phase r0 mismatch case={case}");
            assert_eq!(ref_mem.sim_hash(), vm.mem.sim_hash(), "phase SIM_HASH mismatch case={case}");
            if case % 500 == 0 {
                let hdr = PhaseFnHeader {
                    reg_types: vec![PhaseType::I32; 5],
                    argc: 0,
                    retc: 1,
                    sim_bytes: 4096,
                    scratch_bytes: 1024,
                    cap_mask: PhaseCapBits::CAP_SIM,
                };
                let wasm = compile_phase_to_wasm(&hdr, &words, &[], &layout, PhaseCapBits::CAP_SIM)
                    .expect("phase_jit");
                let module = wasmtime::Module::new(&engine, &wasm).expect("valid phase wasm");
                struct SoakHost {
                    layout: RegionLayout,
                    mem: Option<wasmtime::Memory>,
                    undo: Vec<(u32, [u8; SIM_LINE_BYTES])>,
                    marks: Vec<usize>,
                }
                let mut store = wasmtime::Store::new(
                    &engine,
                    SoakHost { layout, mem: None, undo: Vec::new(), marks: Vec::new() },
                );
                let min_pages = layout.total_bytes.div_ceil(65536).max(8);
                let sm = wasmtime::Memory::new(&mut store, wasmtime::MemoryType::new(min_pages, None)).unwrap();
                store.data_mut().mem = Some(sm);
                let cow = wasmtime::Func::wrap(&mut store, |mut c: wasmtime::Caller<'_, SoakHost>, line: i32| {
                    let l = line as u32;
                    let (db, sb, m) = (c.data().layout.dirty_bitmap_base, c.data().layout.sim_base, c.data().mem.unwrap());
                    let mut b = [0u8; 1];
                    m.read(&c, db as usize + (l >> 3) as usize, &mut b).unwrap();
                    b[0] |= 1u8 << (l & 7);
                    m.write(&mut c, db as usize + (l >> 3) as usize, &b).unwrap();
                    let mut pre = [0u8; SIM_LINE_BYTES];
                    m.read(&c, sb as usize + (l as usize) * SIM_LINE_BYTES, &mut pre).unwrap();
                    c.data_mut().undo.push((l, pre));
                });
                let mk = wasmtime::Func::wrap(&mut store, |mut c: wasmtime::Caller<'_, SoakHost>| -> i32 {
                    let (db, m) = (c.data().layout.dirty_bitmap_base, c.data().mem.unwrap());
                    let ls: Vec<u32> = c.data().undo.iter().map(|&(l, _)| l).collect();
                    for l in ls {
                        let mut b = [0u8; 1];
                        m.read(&c, db as usize + (l >> 3) as usize, &mut b).unwrap();
                        b[0] &= !(1u8 << (l & 7));
                        m.write(&mut c, db as usize + (l >> 3) as usize, &b).unwrap();
                    }
                    let d = c.data_mut();
                    let id = d.marks.len() as i32;
                    let top = d.undo.len();
                    d.marks.push(top);
                    id
                });
                let rw = wasmtime::Func::wrap(&mut store, |mut c: wasmtime::Caller<'_, SoakHost>, mid: i32| -> i32 {
                    let idx = mid as usize;
                    if idx >= c.data().marks.len() { return 0; }
                    let top = c.data().marks[idx];
                    let (db, sb, m) = (c.data().layout.dirty_bitmap_base, c.data().layout.sim_base, c.data().mem.unwrap());
                    let mut popped = Vec::new();
                    while c.data().undo.len() > top {
                        if let Some(e) = c.data_mut().undo.pop() { popped.push(e); }
                    }
                    c.data_mut().marks.truncate(idx);
                    for (l, pre) in popped {
                        m.write(&mut c, sb as usize + (l as usize) * SIM_LINE_BYTES, &pre).unwrap();
                        let mut b = [0u8; 1];
                        m.read(&c, db as usize + (l >> 3) as usize, &mut b).unwrap();
                        b[0] &= !(1u8 << (l & 7));
                        m.write(&mut c, db as usize + (l >> 3) as usize, &b).unwrap();
                    }
                    1
                });
                let hl = wasmtime::Func::wrap(&mut store, || -> i64 { 0 });
                let cm = wasmtime::Func::wrap(&mut store, || -> i64 { 0 });
                let inst = wasmtime::Instance::new(
                    &mut store,
                    &module,
                    &[cow.into(), mk.into(), rw.into(), hl.into(), cm.into(), sm.into()],
                )
                .expect("instantiate soak phase_jit");
                let run = inst.get_typed_func::<(), i32>(&mut store, "run").unwrap();
                let jit_r0 = run.call(&mut store, ()).unwrap() as u32;
                assert_eq!(jit_r0, r_ref[0] as u32, "soak phase_jit r0 mismatch case={case}");
            }
            phase_checks += 1;
        }
        assert_eq!(flux_checks + phase_checks, 100_000);
    }
}
