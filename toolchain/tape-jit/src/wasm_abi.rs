//! Minimal `#![no_std]` `wasm32` C-ABI exports for thin `engine.wasm` (`<= 350 KiB` compressed):
//! exposes the wired CCG Spell Workbench, Tier-0 `wrela-tape-jit`, and `.wtape` header decoder
//! directly to `web/host.ts` and `web/ui/*`.

#![allow(unsafe_code)]

use alloc::string::String;
use alloc::vec::Vec;
use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

use crate::workbench::{compile_utterance_json, spell_tree_json};
use crate::wtape::parse_wtape_header;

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
