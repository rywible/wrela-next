//! Minimal `#![no_std]` `wasm32` C-ABI exports for thin `engine.wasm` (`<= 350 KiB` compressed):
//! exposes the wired CCG Spell Workbench, Tier-0 `wrela-tape-jit`, and `.wtape` header decoder
//! directly to `web/host.ts` and `web/ui/*`.

#![allow(unsafe_code)]

use alloc::string::String;
use alloc::vec::Vec;
use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

use crate::simd::eval_packet_val_and_grad;
use crate::simd_chunk::{ChunkProfile, eval_batch_chunked};
use crate::verify_zk_packet;
use crate::wasm_jit::compile_v5_to_wasm_simd128;
use crate::workbench::{compile_utterance_json, spell_tree_json};
use crate::wtape::{decode_wtape_v2_verified, parse_wtape_header};

/// Simple 2 MiB bump allocator with resettable arena for `#![no_std]` `wasm32` runtime calls.
const ARENA_BYTES: usize = 2 * 1024 * 1024;

struct BumpArena {
    buf: UnsafeCell<[u8; ARENA_BYTES]>,
    head: UnsafeCell<usize>,
}

unsafe impl Sync for BumpArena {}

#[global_allocator]
static ALLOCATOR: BumpArena = BumpArena {
    buf: UnsafeCell::new([0u8; ARENA_BYTES]),
    head: UnsafeCell::new(0),
};

unsafe impl GlobalAlloc for BumpArena {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let align = layout.align().max(8);
        let size = layout.size();
        let head = unsafe { &mut *self.head.get() };
        let aligned = (*head + (align - 1)) & !(align - 1);
        let next = aligned.saturating_add(size);
        if next > ARENA_BYTES {
            // Wrap transient workbench scratch arena safely when idle.
            *head = size;
            return unsafe { (*self.buf.get()).as_mut_ptr() };
        }
        *head = next;
        unsafe { (*self.buf.get()).as_mut_ptr().add(aligned) }
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[panic_handler]
fn panic_handler(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

struct LastOut {
    bytes: UnsafeCell<Vec<u8>>,
}

unsafe impl Sync for LastOut {}

static LAST_OUT: LastOut = LastOut { bytes: UnsafeCell::new(Vec::new()) };

fn store_out(s: String) -> u32 {
    let v = unsafe { &mut *LAST_OUT.bytes.get() };
    *v = s.into_bytes();
    v.len() as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn wrela_out_ptr() -> *const u8 {
    unsafe { (*LAST_OUT.bytes.get()).as_ptr() }
}

#[unsafe(no_mangle)]
pub extern "C" fn wrela_alloc(len: u32) -> *mut u8 {
    let Ok(layout) = Layout::from_size_align(len as usize, 8) else {
        return core::ptr::null_mut();
    };
    unsafe { ALLOCATOR.alloc(layout) }
}

#[unsafe(no_mangle)]
pub extern "C" fn wrela_spell_tree_json() -> u32 {
    store_out(spell_tree_json())
}

#[unsafe(no_mangle)]
pub extern "C" fn wrela_spell_compile_json(
    utt_ptr: *const u8,
    utt_len: u32,
    inc_ptr: *const u8,
    inc_len: u32,
) -> u32 {
    let utt = if utt_ptr.is_null() || utt_len == 0 {
        ""
    } else {
        let slice = unsafe { core::slice::from_raw_parts(utt_ptr, utt_len as usize) };
        core::str::from_utf8(slice).unwrap_or("")
    };
    let inc = if inc_ptr.is_null() || inc_len == 0 {
        "burn air strike"
    } else {
        let slice = unsafe { core::slice::from_raw_parts(inc_ptr, inc_len as usize) };
        core::str::from_utf8(slice).unwrap_or("burn air strike")
    };
    store_out(compile_utterance_json(utt, inc))
}

#[unsafe(no_mangle)]
pub extern "C" fn wrela_wtape_inspect_json(ptr: *const u8, len: u32) -> u32 {
    if ptr.is_null() || len == 0 {
        return store_out(String::from("{\"ok\":false,\"error\":\"empty\"}"));
    }
    let slice = unsafe { core::slice::from_raw_parts(ptr, len as usize) };
    match parse_wtape_header(slice) {
        Ok(h) => store_out(alloc::format!(
            "{{\"ok\":true,\"version\":{},\"dictId\":{},\"coarseCount\":{},\"coarseBytes\":{},\"fineBytes\":{}}}",
            h.version, h.dict_id, h.coarse_count, h.coarse_compressed_bytes, h.fine_compressed_bytes
        )),
        Err(_) => store_out(String::from("{\"ok\":false,\"error\":\"invalid_wtape\"}")),
    }
}

/// Verifies a single-MTU compact 32-bit `WTZ2` packet and evaluates `(d, nx, ny, nz)` in ONE
/// explicit WASM-SIMD128 `f32x4` tetrahedral pass (`eval_packet_4`).
#[unsafe(no_mangle)]
pub extern "C" fn wrela_spell_eval_4_json(
    pkt_ptr: *const u8,
    pkt_len: u32,
    x: f32,
    y: f32,
    z: f32,
    eps: f32,
) -> u32 {
    if pkt_ptr.is_null() || pkt_len == 0 {
        return store_out(String::from("{\"ok\":false,\"error\":\"empty\"}"));
    }
    let slice = unsafe { core::slice::from_raw_parts(pkt_ptr, pkt_len as usize) };
    match verify_zk_packet(slice) {
        Ok(pkt) => {
            let (vg, _) = eval_packet_val_and_grad(&pkt, [x, y, z], eps);
            store_out(alloc::format!(
                "{{\"ok\":true,\"d\":{:.6},\"nx\":{:.6},\"ny\":{:.6},\"nz\":{:.6},\"ops\":{},\"consts\":{}}}",
                vg[0],
                vg[1],
                vg[2],
                vg[3],
                pkt.ops.len(),
                pkt.consts.len()
            ))
        }
        Err(_) => store_out(String::from("{\"ok\":false,\"error\":\"invalid_packet\"}")),
    }
}

/// Verifies an Ed25519-signed `.wtape` v2 bundle against a 32-byte trusted public key and stores
/// the verified payload bytes into `LAST_OUT`, returning the payload length (or `0` on failure).
#[unsafe(no_mangle)]
pub extern "C" fn wrela_wtape_verify_v2(
    bundle_ptr: *const u8,
    bundle_len: u32,
    pubkey_ptr: *const u8,
) -> u32 {
    if bundle_ptr.is_null() || bundle_len == 0 || pubkey_ptr.is_null() {
        return 0;
    }
    let slice = unsafe { core::slice::from_raw_parts(bundle_ptr, bundle_len as usize) };
    let pk_slice = unsafe { core::slice::from_raw_parts(pubkey_ptr, 32) };
    let mut pk = [0u8; 32];
    pk.copy_from_slice(pk_slice);
    match decode_wtape_v2_verified(slice, &[], &pk) {
        Ok(b) => {
            let v = unsafe { &mut *LAST_OUT.bytes.get() };
            *v = b.payload;
            v.len() as u32
        }
        Err(_) => 0,
    }
}

/// Compiles a certified Tape v5 word stream into a deterministic WASM-SIMD128 module (`LAST_OUT`),
/// returning the emitted WASM byte length (or `0` if the Tape requires the chunked VM fallback).
#[unsafe(no_mangle)]
pub extern "C" fn wrela_tape_jit_compile_v5(
    ops_ptr: *const u32,
    ops_len: u32,
    consts_ptr: *const f32,
    consts_len: u32,
    out_reg: u32,
) -> u32 {
    if ops_ptr.is_null() || ops_len == 0 {
        return 0;
    }
    let ops = unsafe { core::slice::from_raw_parts(ops_ptr, ops_len as usize) };
    let consts = if consts_ptr.is_null() || consts_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(consts_ptr, consts_len as usize) }
    };
    match compile_v5_to_wasm_simd128(ops, consts, out_reg as u8, true) {
        Ok(wasm) => {
            let v = unsafe { &mut *LAST_OUT.bytes.get() };
            *v = wasm;
            v.len() as u32
        }
        Err(_) => 0,
    }
}

/// Evaluates a Tape v5 word stream over a SoA `(px, py, pz)` batch via the predicated chunked
/// SIMD VM (`Reg16` profile on WASM) and writes `count` `f32` outputs to `out_ptr`.
#[unsafe(no_mangle)]
pub extern "C" fn wrela_tape_eval_chunk_v5(
    ops_ptr: *const u32,
    ops_len: u32,
    consts_ptr: *const f32,
    consts_len: u32,
    px_ptr: *const f32,
    py_ptr: *const f32,
    pz_ptr: *const f32,
    out_ptr: *mut f32,
    count: u32,
    out_reg: u32,
) {
    if ops_ptr.is_null()
        || ops_len == 0
        || px_ptr.is_null()
        || py_ptr.is_null()
        || pz_ptr.is_null()
        || out_ptr.is_null()
        || count == 0
    {
        return;
    }
    let ops = unsafe { core::slice::from_raw_parts(ops_ptr, ops_len as usize) };
    let consts = if consts_ptr.is_null() || consts_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(consts_ptr, consts_len as usize) }
    };
    let n = count as usize;
    let px = unsafe { core::slice::from_raw_parts(px_ptr, n) };
    let py = unsafe { core::slice::from_raw_parts(py_ptr, n) };
    let pz = unsafe { core::slice::from_raw_parts(pz_ptr, n) };
    let out = unsafe { core::slice::from_raw_parts_mut(out_ptr, n) };
    eval_batch_chunked(ops, consts, px, py, pz, out, out_reg as u8, ChunkProfile::native());
}
