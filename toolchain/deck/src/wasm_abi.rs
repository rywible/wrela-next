//! Minimal `#![no_std]` `wasm32` C-ABI Exports for `deck.wasm` (`<= 96 KiB` raw / `<= 42 KiB` Brotli).
//!
//! Zero `core::fmt`, zero `flt2dec`, zero JSON formatting, zero game-specific workbench logic,
//! zero wrapping `BumpArena` (uses a non-wrapping fixed-region coalescing free-list allocator).
//! All IPC between `web/host.ts` and `deck.wasm` is binary little-endian slices inside the single
//! non-shared `WebAssembly.Memory` (`shared: false`, Safari-safe).

#![allow(unsafe_code)]

use alloc::vec::Vec;
use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

use crate::ed25519::verify_ed25519;
use crate::flux_jit::{compile_flux_to_wasm_simd128, compile_modal16_audio_wasm};
use crate::mem_layout::{RegionLayout, SpellLruTable};
use crate::phase_jit::compile_phase_to_wasm;
use crate::phase_vm::DeckRuntime;
use crate::simd_chunk::{ChunkProfile, eval_batch_chunked};
use wrela_isa::phase::{
    PhaseCapBits, PhaseFnHeader, PhaseType, SIM_LINE_BYTES, phi_norm_128, unpack_type_table,
};
use wrela_isa::wreel::{
    WREEL_HEADER_BYTES, WreelBundle, parse_wreel_header, wreel_signing_message,
};

/// Non-wrapping coalescing block allocator over a 16-byte-aligned static 4 MiB linear heap.
const HEAP_BYTES: usize = 4 * 1024 * 1024;
const HEADER_WORDS: usize = 2; // [size_bytes, used_flag (0=free, 1=used)]

#[repr(align(16))]
struct AlignedHeap([u8; HEAP_BYTES]);

struct FreeListGlobalAlloc {
    buf: UnsafeCell<AlignedHeap>,
    inited: UnsafeCell<bool>,
}

unsafe impl Sync for FreeListGlobalAlloc {}

#[global_allocator]
static ALLOCATOR: FreeListGlobalAlloc = FreeListGlobalAlloc {
    buf: UnsafeCell::new(AlignedHeap([0u8; HEAP_BYTES])),
    inited: UnsafeCell::new(false),
};

/// Dedicated 64-byte-aligned static linear memory arena for `phase_jit` `RegionLayout`,
/// completely disjoint from `deck.wasm`'s stack, `.data`, and `ALLOCATOR.buf`.
const ARENA_SIM_BYTES: u32 = 64 * 1024;
const ARENA_SCRATCH_BYTES: u32 = 32 * 1024;
const ARENA_PERSIST_BYTES: u32 = 16 * 1024;
const ARENA_DATA_BYTES: u32 = 16 * 1024;
const DECK_ARENA_BYTES: usize = 256 * 1024;

#[repr(align(64))]
struct AlignedArena([u8; DECK_ARENA_BYTES]);

struct ArenaCell {
    buf: UnsafeCell<AlignedArena>,
    undo: UnsafeCell<Vec<(u32, [u8; SIM_LINE_BYTES])>>,
    marks: UnsafeCell<Vec<(usize, [u64; 2])>>,
    hash_dirty: UnsafeCell<Vec<(u32, [u8; SIM_LINE_BYTES])>>,
    sim_hash: UnsafeCell<[u64; 2]>,
}

unsafe impl Sync for ArenaCell {}

static DECK_ARENA: ArenaCell = ArenaCell {
    buf: UnsafeCell::new(AlignedArena([0u8; DECK_ARENA_BYTES])),
    undo: UnsafeCell::new(Vec::new()),
    marks: UnsafeCell::new(Vec::new()),
    hash_dirty: UnsafeCell::new(Vec::new()),
    sim_hash: UnsafeCell::new([0u64; 2]),
};

#[inline]
fn deck_arena_layout() -> RegionLayout {
    let base = unsafe { (*DECK_ARENA.buf.get()).0.as_ptr() as u32 };
    RegionLayout::at_base(
        base,
        ARENA_SIM_BYTES,
        ARENA_SCRATCH_BYTES,
        ARENA_PERSIST_BYTES,
        ARENA_DATA_BYTES,
    )
}

impl FreeListGlobalAlloc {
    #[inline]
    unsafe fn ensure_init(&self) {
        let inited = unsafe { &mut *self.inited.get() };
        if !*inited {
            *inited = true;
            let base = unsafe { (*self.buf.get()).0.as_mut_ptr() as *mut usize };
            unsafe {
                *base = HEAP_BYTES;
                *base.add(1) = 0; // free
            }
        }
    }
}

unsafe impl GlobalAlloc for FreeListGlobalAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { self.ensure_init() };
        let align = layout.align().max(8);
        if !align.is_power_of_two() {
            return core::ptr::null_mut();
        }
        let hdr_bytes = HEADER_WORDS * core::mem::size_of::<usize>();
        let Some(req) = layout.size().max(8).checked_add(7).map(|x| x & !7) else {
            return core::ptr::null_mut();
        };
        let base = unsafe { (*self.buf.get()).0.as_mut_ptr() };
        let base_addr = base as usize;
        let mut off = 0usize;
        while off + hdr_bytes <= HEAP_BYTES {
            let hdr = unsafe { base.add(off) as *mut usize };
            let blk_sz = unsafe { *hdr };
            let used = unsafe { *hdr.add(1) };
            if blk_sz < hdr_bytes {
                return core::ptr::null_mut();
            }
            if used == 0 {
                let Some(abs_data) = base_addr.checked_add(off).and_then(|x| x.checked_add(hdr_bytes)) else {
                    return core::ptr::null_mut();
                };
                let Some(abs_aligned) = abs_data.checked_add(align - 1).map(|x| x & !(align - 1)) else {
                    return core::ptr::null_mut();
                };
                let rel_aligned = abs_aligned - base_addr;
                let Some(total_need) = (rel_aligned - off).checked_add(req) else {
                    return core::ptr::null_mut();
                };
                // Keep split block header 16-byte aligned.
                let Some(total_aligned) = total_need.checked_add(15).map(|x| x & !15) else {
                    return core::ptr::null_mut();
                };
                if total_aligned <= blk_sz {
                    let rem = blk_sz - total_aligned;
                    if rem >= hdr_bytes + 16 {
                        unsafe {
                            *hdr = total_aligned;
                            *hdr.add(1) = 1;
                            let next_hdr = base.add(off + total_aligned) as *mut usize;
                            *next_hdr = rem;
                            *next_hdr.add(1) = 0;
                        }
                    } else {
                        unsafe {
                            *hdr.add(1) = 1;
                        }
                    }
                    return unsafe { base.add(rel_aligned) };
                }
            }
            off += blk_sz;
        }
        core::ptr::null_mut()
    }

    unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
        if ptr.is_null() {
            return;
        }
        let base = unsafe { (*self.buf.get()).0.as_mut_ptr() };
        let hdr_bytes = HEADER_WORDS * core::mem::size_of::<usize>();
        let target = (ptr as usize).saturating_sub(base as usize);
        let mut off = 0usize;
        let mut prev_off: Option<usize> = None;
        while off + hdr_bytes <= HEAP_BYTES {
            let hdr = unsafe { base.add(off) as *mut usize };
            let blk_sz = unsafe { *hdr };
            if blk_sz < hdr_bytes {
                return;
            }
            if target >= off + hdr_bytes && target < off + blk_sz {
                unsafe {
                    *hdr.add(1) = 0; // mark free
                    let next_off = off + blk_sz;
                    if next_off + hdr_bytes <= HEAP_BYTES {
                        let nh = base.add(next_off) as *mut usize;
                        if *nh.add(1) == 0 {
                            *hdr = blk_sz + *nh;
                        }
                    }
                    if let Some(po) = prev_off {
                        let ph = base.add(po) as *mut usize;
                        if *ph.add(1) == 0 {
                            *ph += *hdr;
                        }
                    }
                }
                return;
            }
            prev_off = Some(off);
            off += blk_sz;
        }
    }
}

#[panic_handler]
fn panic_handler(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

struct DeckCell {
    rt: UnsafeCell<Option<DeckRuntime>>,
    out: UnsafeCell<Vec<u8>>,
    lru: UnsafeCell<SpellLruTable>,
    bundle: UnsafeCell<Option<WreelBundle>>,
}

unsafe impl Sync for DeckCell {}

static DECK: DeckCell = DeckCell {
    rt: UnsafeCell::new(None),
    out: UnsafeCell::new(Vec::new()),
    lru: UnsafeCell::new(SpellLruTable::new()),
    bundle: UnsafeCell::new(None),
};

fn runtime_mut() -> &'static mut DeckRuntime {
    let slot = unsafe { &mut *DECK.rt.get() };
    slot.get_or_insert_with(|| DeckRuntime::new(64 * 1024, 256 * 1024, 64 * 1024, &[]))
}

fn store_out(bytes: Vec<u8>) -> u32 {
    let out = unsafe { &mut *DECK.out.get() };
    *out = bytes;
    out.len() as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn deck_out_ptr() -> *const u8 {
    unsafe { (*DECK.out.get()).as_ptr() }
}

#[unsafe(no_mangle)]
pub extern "C" fn deck_alloc(len: u32) -> *mut u8 {
    let Ok(layout) = Layout::from_size_align((len as usize).max(8), 8) else {
        return core::ptr::null_mut();
    };
    unsafe { ALLOCATOR.alloc(layout) }
}

#[unsafe(no_mangle)]
pub extern "C" fn deck_free(ptr: *mut u8, len: u32) {
    if let Ok(layout) = Layout::from_size_align((len as usize).max(8), 8) {
        unsafe { ALLOCATOR.dealloc(ptr, layout) };
    }
}

/// Verifies an Ed25519-signed `.wreel` bundle (when `pubkey_ptr != null`) and loads it into DECK.
/// Returns `1` on success, `0` on failure.
#[unsafe(no_mangle)]
pub extern "C" fn deck_load_wreel(
    wreel_ptr: *const u8,
    wreel_len: u32,
    pubkey_ptr: *const u8,
) -> u32 {
    if wreel_ptr.is_null() || (wreel_len as usize) < WREEL_HEADER_BYTES {
        return 0;
    }
    let slice = unsafe { core::slice::from_raw_parts(wreel_ptr, wreel_len as usize) };
    if parse_wreel_header(slice).is_err() {
        return 0;
    }
    let Ok(bundle) = WreelBundle::decode(slice) else {
        return 0;
    };
    let privileged = (bundle.phase_cap_mask & (PhaseCapBits::CAP_GRAPH.0 | PhaseCapBits::CAP_IO.0)) != 0;
    if privileged && pubkey_ptr.is_null() {
        return 0;
    }
    if !pubkey_ptr.is_null() {
        let Some(msg) = wreel_signing_message(slice) else {
            return 0;
        };
        let pk_slice = unsafe { core::slice::from_raw_parts(pubkey_ptr, 32) };
        let mut pk = [0u8; 32];
        pk.copy_from_slice(pk_slice);
        if !verify_ed25519(&pk, &msg, &bundle.signature) {
            return 0;
        }
    }
    let rt = unsafe { &mut *DECK.rt.get() };
    *rt = Some(DeckRuntime::new(64 * 1024, 256 * 1024, 64 * 1024, &bundle.data_section));
    let bslot = unsafe { &mut *DECK.bundle.get() };
    *bslot = Some(bundle);
    1
}

/// Acquires a fixed-partition `funcref` Table slot (`64..128`) for a 128-bit content digest.
/// Returns `(slot << 1) | (hit as u32)`.
#[unsafe(no_mangle)]
pub extern "C" fn deck_spell_lru_acquire(digest_ptr: *const u8) -> u32 {
    if digest_ptr.is_null() {
        return 0;
    }
    let s = unsafe { core::slice::from_raw_parts(digest_ptr, 16) };
    let mut d = [0u8; 16];
    d.copy_from_slice(s);
    let (slot, hit) = unsafe { (*DECK.lru.get()).acquire(d) };
    (slot << 1) | u32::from(hit)
}

#[unsafe(no_mangle)]
pub extern "C" fn deck_sim_mark() -> u32 {
    runtime_mut().mem.sim_mark()
}

#[unsafe(no_mangle)]
pub extern "C" fn deck_sim_rewind(mark: u32) -> u32 {
    u32::from(runtime_mut().mem.sim_rewind(mark))
}

/// Computes `φ_norm` XOR-128 `SIM_HASH`, writes 16 bytes to `deck_out_ptr()`, and returns `16`.
#[unsafe(no_mangle)]
pub extern "C" fn deck_sim_hash() -> u32 {
    let h = runtime_mut().mem.sim_hash();
    let mut buf = Vec::with_capacity(16);
    buf.extend_from_slice(&h[0].to_le_bytes());
    buf.extend_from_slice(&h[1].to_le_bytes());
    store_out(buf)
}

/// Compiles a certified `FLUX` word stream into shared-memory WASM-SIMD128 stored in `deck_out_ptr()`.
#[unsafe(no_mangle)]
pub extern "C" fn deck_jit_flux(
    words_ptr: *const u32,
    words_len: u32,
    consts_ptr: *const f32,
    consts_len: u32,
    out_reg: u32,
) -> u32 {
    if words_ptr.is_null() || words_len == 0 {
        return 0;
    }
    let words = unsafe { core::slice::from_raw_parts(words_ptr, words_len as usize) };
    let consts = if consts_ptr.is_null() || consts_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(consts_ptr, consts_len as usize) }
    };
    match compile_flux_to_wasm_simd128(words, consts, out_reg as u8, 16) {
        Ok(wasm) => store_out(wasm),
        Err(_) => 0,
    }
}

/// Emits the `< 1.5 KiB` standalone WASM-SIMD128 `MODAL16` AudioWorklet module into `deck_out_ptr()`.
#[unsafe(no_mangle)]
pub extern "C" fn deck_jit_modal16() -> u32 {
    store_out(compile_modal16_audio_wasm())
}

/// `phase_jit` host import `("deck", "sim_cow_line")` operating on the dedicated `DECK_ARENA`.
#[unsafe(no_mangle)]
pub extern "C" fn sim_cow_line(line: u32) {
    let layout = deck_arena_layout();
    let max_lines = (ARENA_SIM_BYTES / SIM_LINE_BYTES as u32) + 1;
    if line >= max_lines {
        return;
    }
    unsafe {
        let db_ptr = (layout.dirty_bitmap_base + (line >> 3)) as *mut u8;
        let bit = 1u8 << (line & 7);
        if (*db_ptr & bit) != 0 {
            return;
        }
        *db_ptr |= bit;
        let sim_src = (layout.sim_base + line * SIM_LINE_BYTES as u32) as *const u8;
        let mut pre = [0u8; SIM_LINE_BYTES];
        core::ptr::copy_nonoverlapping(sim_src, pre.as_mut_ptr(), SIM_LINE_BYTES);
        (*DECK_ARENA.undo.get()).push((line, pre));
        (*DECK_ARENA.hash_dirty.get()).push((line, pre));
    }
}

fn flush_arena_sim_hash() -> [u64; 2] {
    let layout = deck_arena_layout();
    unsafe {
        let h = &mut *DECK_ARENA.sim_hash.get();
        let hd = &mut *DECK_ARENA.hash_dirty.get();
        for (line, pre) in hd.drain(..) {
            let sim_src = (layout.sim_base + line * SIM_LINE_BYTES as u32) as *const u8;
            let mut cur = [0u8; SIM_LINE_BYTES];
            core::ptr::copy_nonoverlapping(sim_src, cur.as_mut_ptr(), SIM_LINE_BYTES);
            let oh = phi_norm_128(line, &pre);
            let nh = phi_norm_128(line, &cur);
            h[0] ^= oh[0] ^ nh[0];
            h[1] ^= oh[1] ^ nh[1];
        }
        *h
    }
}

/// `phase_jit` host import `("deck", "sim_mark")` operating on `DECK_ARENA`.
#[unsafe(no_mangle)]
pub extern "C" fn sim_mark() -> u32 {
    let layout = deck_arena_layout();
    let h = flush_arena_sim_hash();
    unsafe {
        let undo = &*DECK_ARENA.undo.get();
        for &(line, _) in undo {
            let db_ptr = (layout.dirty_bitmap_base + (line >> 3)) as *mut u8;
            *db_ptr &= !(1u8 << (line & 7));
        }
        let marks = &mut *DECK_ARENA.marks.get();
        let id = marks.len() as u32;
        marks.push((undo.len(), h));
        id
    }
}

/// `phase_jit` host import `("deck", "sim_rewind")` operating on `DECK_ARENA`.
#[unsafe(no_mangle)]
pub extern "C" fn sim_rewind(mark: u32) -> u32 {
    let layout = deck_arena_layout();
    unsafe {
        let marks = &mut *DECK_ARENA.marks.get();
        let idx = mark as usize;
        if idx >= marks.len() {
            return 0;
        }
        let (top, saved_h) = marks[idx];
        let undo = &mut *DECK_ARENA.undo.get();
        while undo.len() > top {
            if let Some((line, pre)) = undo.pop() {
                let sim_dst = (layout.sim_base + line * SIM_LINE_BYTES as u32) as *mut u8;
                core::ptr::copy_nonoverlapping(pre.as_ptr(), sim_dst, SIM_LINE_BYTES);
                let db_ptr = (layout.dirty_bitmap_base + (line >> 3)) as *mut u8;
                *db_ptr &= !(1u8 << (line & 7));
            }
        }
        (*DECK_ARENA.hash_dirty.get()).clear();
        marks.truncate(idx);
        *DECK_ARENA.sim_hash.get() = saved_h;
        1
    }
}

/// `phase_jit` host import `("deck", "sim_hash_lo")` operating on `DECK_ARENA`.
#[unsafe(no_mangle)]
pub extern "C" fn sim_hash_lo() -> i64 {
    let layout = deck_arena_layout();
    let h = flush_arena_sim_hash();
    // Clear dirty bits for lines that were hashed so subsequent writes re-trigger hash tracking.
    unsafe {
        for &(line, _) in &*DECK_ARENA.undo.get() {
            let db_ptr = (layout.dirty_bitmap_base + (line >> 3)) as *mut u8;
            *db_ptr &= !(1u8 << (line & 7));
        }
    }
    h[0] as i64
}

/// `phase_jit` host import `("deck", "sim_commit")` operating on `DECK_ARENA`.
#[unsafe(no_mangle)]
pub extern "C" fn sim_commit() -> i64 {
    let layout = deck_arena_layout();
    let h = flush_arena_sim_hash();
    unsafe {
        let undo = &mut *DECK_ARENA.undo.get();
        for &(line, _) in undo.iter() {
            let db_ptr = (layout.dirty_bitmap_base + (line >> 3)) as *mut u8;
            *db_ptr &= !(1u8 << (line & 7));
        }
        undo.clear();
        (*DECK_ARENA.marks.get()).clear();
    }
    h[0] as i64
}

/// Compiles a certified `PHASE` function stream into non-shared WASM stored in `deck_out_ptr()`,
/// targeting the dedicated disjoint `DECK_ARENA` linear memory region.
#[unsafe(no_mangle)]
pub extern "C" fn deck_jit_phase(
    words_ptr: *const u32,
    words_len: u32,
    types_ptr: *const u8,
    types_len: u32,
    n_regs: u32,
    cap_mask: u32,
) -> u32 {
    if words_ptr.is_null() || words_len == 0 || types_ptr.is_null() {
        return 0;
    }
    let words = unsafe { core::slice::from_raw_parts(words_ptr, words_len as usize) };
    let tbytes = unsafe { core::slice::from_raw_parts(types_ptr, types_len as usize) };
    let Some(reg_types) = unpack_type_table(tbytes, n_regs as usize) else {
        return 0;
    };
    let hdr = PhaseFnHeader {
        reg_types,
        argc: 0,
        retc: 1,
        sim_bytes: ARENA_SIM_BYTES,
        scratch_bytes: ARENA_SCRATCH_BYTES,
        cap_mask: PhaseCapBits(cap_mask),
    };
    let layout = deck_arena_layout();
    match compile_phase_to_wasm(&hdr, words, &[], &layout, PhaseCapBits(cap_mask)) {
        Ok(wasm) => store_out(wasm),
        Err(_) => 0,
    }
}

/// Evaluates a `FLUX` stream via the predicated SIMD chunked VM (`Reg16` profile on WASM).
#[unsafe(no_mangle)]
pub extern "C" fn deck_eval_flux_chunk(
    words_ptr: *const u32,
    words_len: u32,
    consts_ptr: *const f32,
    consts_len: u32,
    px_ptr: *const f32,
    py_ptr: *const f32,
    pz_ptr: *const f32,
    out_ptr: *mut f32,
    count: u32,
    out_reg: u32,
) {
    if words_ptr.is_null()
        || words_len == 0
        || px_ptr.is_null()
        || py_ptr.is_null()
        || pz_ptr.is_null()
        || out_ptr.is_null()
        || count == 0
    {
        return;
    }
    let words = unsafe { core::slice::from_raw_parts(words_ptr, words_len as usize) };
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
    eval_batch_chunked(words, consts, px, py, pz, out, out_reg as u8, ChunkProfile::native());
}

/// Runs a `PHASE` function via `phase_vm` and returns `r0 as u32`.
#[unsafe(no_mangle)]
pub extern "C" fn deck_exec_phase_vm(words_ptr: *const u32, words_len: u32) -> u32 {
    if words_ptr.is_null() || words_len == 0 {
        return 0;
    }
    let words = unsafe { core::slice::from_raw_parts(words_ptr, words_len as usize) };
    match runtime_mut().exec_phase_vm(words, &[], &[], 16_384) {
        Ok(regs) => regs[0] as u32,
        Err(_) => 0,
    }
}

/// Helper to keep `PhaseType` reachable for `unpack_type_table` consumers.
#[inline]
pub const fn _phase_type_tag(t: PhaseType) -> u8 {
    t as u8
}
