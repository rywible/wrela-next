//! Fixed Power-of-2 `DECK` Linear Memory Layout, Non-Wrapping Free-List Allocator,
//! and Fixed-Partition `funcref` Table + 64-Slot Live Spell LRU (`docs/plans/tape-native-architecture.md` §5.2.1).
//!
//! Layout inside `1` non-shared `WebAssembly.Memory` (`shared: false`, Safari-safe):
//! `DECK_STATE | DIRTY_BITMAP | UNDO_RING | SIM (+64B pad) | SCRATCH (+64B pad) | PERSIST (+64B pad) | DATA (+64B pad) | GPU_RING | HEAP`

use alloc::vec::Vec;
use wrela_isa::phase::{REGION_GUARD_BYTES, SIM_LINE_BYTES};

/// Fixed `WebAssembly.Table` partition constants (`256` pre-allocated `funcref` slots).
pub const TABLE_BUNDLE_BASE: u32 = 0;
pub const TABLE_BUNDLE_CAP: u32 = 64;
pub const TABLE_SPELL_LRU_BASE: u32 = 64;
pub const TABLE_SPELL_LRU_CAP: u32 = 64;
pub const TABLE_INDIRECT_BASE: u32 = 128;
pub const TABLE_INDIRECT_CAP: u32 = 128;
pub const TABLE_TOTAL_SLOTS: u32 = 256;

/// Compile-time base offsets & power-of-2 masks passed into `phase_jit` as WASM `memarg.offset` immediates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionLayout {
    pub dirty_bitmap_base: u32,
    pub undo_ring_base: u32,
    pub sim_base: u32,
    pub sim_mask: u32,
    pub scratch_base: u32,
    pub scratch_mask: u32,
    pub persist_base: u32,
    pub persist_mask: u32,
    pub data_base: u32,
    pub data_mask: u32,
    pub gpu_ring_base: u32,
    pub gpu_ring_bytes: u32,
    pub total_bytes: u32,
}

impl RegionLayout {
    /// Computes a power-of-2 partitioned layout starting at linear address `base` with `64 B`
    /// guard pads between every region. When `base == 0`, reserves `4 KiB` at address `0` for null
    /// guard + control header.
    pub fn at_base(
        base: u32,
        sim_bytes: u32,
        scratch_bytes: u32,
        persist_bytes: u32,
        data_bytes: u32,
    ) -> Self {
        let sim_sz = sim_bytes.max(SIM_LINE_BYTES as u32).next_power_of_two();
        let scratch_sz = scratch_bytes.max(SIM_LINE_BYTES as u32).next_power_of_two();
        let persist_sz = persist_bytes.max(SIM_LINE_BYTES as u32).next_power_of_two();
        let data_sz = data_bytes.max(SIM_LINE_BYTES as u32).next_power_of_two();
        let pad = REGION_GUARD_BYTES as u32;

        let dirty_bitmap_base = if base == 0 { 4096u32 } else { (base + 63) & !63 };
        // Cover all SIM cachelines + 1 trailing guard cacheline.
        let dirty_bitmap_bytes = (((sim_sz / SIM_LINE_BYTES as u32) + 1).div_ceil(8)).max(64);
        let dirty_bitmap_aligned = (dirty_bitmap_bytes + 63) & !63;

        let undo_ring_base = dirty_bitmap_base + dirty_bitmap_aligned;
        let undo_ring_bytes = (sim_sz / 4).max(4096);

        let sim_base = (undo_ring_base + undo_ring_bytes + 63) & !63;
        let scratch_base = sim_base + sim_sz + pad;
        let persist_base = scratch_base + scratch_sz + pad;
        let data_base = persist_base + persist_sz + pad;
        let gpu_ring_base = data_base + data_sz + pad;
        let gpu_ring_bytes = 64 * 1024;
        let total_bytes = gpu_ring_base + gpu_ring_bytes;

        Self {
            dirty_bitmap_base,
            undo_ring_base,
            sim_base,
            sim_mask: sim_sz - 1,
            scratch_base,
            scratch_mask: scratch_sz - 1,
            persist_base,
            persist_mask: persist_sz - 1,
            data_base,
            data_mask: data_sz - 1,
            gpu_ring_base,
            gpu_ring_bytes,
            total_bytes,
        }
    }

    /// Computes a power-of-2 partitioned layout with `64 B` guard pads between every region.
    pub fn new(sim_bytes: u32, scratch_bytes: u32, persist_bytes: u32, data_bytes: u32) -> Self {
        Self::at_base(0, sim_bytes, scratch_bytes, persist_bytes, data_bytes)
    }

    /// Standard default layout: `256 KiB` SIM, `64 KiB` SCRATCH, `64 KiB` PERSIST, `64 KiB` DATA.
    pub fn standard() -> Self {
        Self::new(256 * 1024, 64 * 1024, 64 * 1024, 64 * 1024)
    }

    #[inline]
    pub const fn region_base_and_mask(&self, region: wrela_isa::phase::PhaseRegion) -> (u32, u32) {
        match region {
            wrela_isa::phase::PhaseRegion::Scratch => (self.scratch_base, self.scratch_mask),
            wrela_isa::phase::PhaseRegion::Sim => (self.sim_base, self.sim_mask),
            wrela_isa::phase::PhaseRegion::Persist => (self.persist_base, self.persist_mask),
            wrela_isa::phase::PhaseRegion::Data => (self.data_base, self.data_mask),
        }
    }
}

/// Content-addressed `64`-slot LRU table (`TABLE_SPELL_LRU_BASE..+64`) memoizing compiled live
/// spell `funcref` slots by 128-bit digest (`0` table/RSS leaks across 10,000+ live spell compiles).
#[derive(Clone, Debug)]
pub struct SpellLruTable {
    slots: [Option<([u8; 16], u64)>; TABLE_SPELL_LRU_CAP as usize],
    clock: u64,
    pub hits: u64,
    pub misses: u64,
}

impl SpellLruTable {
    pub const fn new() -> Self {
        Self {
            slots: [None; TABLE_SPELL_LRU_CAP as usize],
            clock: 0,
            hits: 0,
            misses: 0,
        }
    }

    /// Looks up or allocates/evicts a table slot in `64..128` for `digest128`.
    /// Returns `(table_slot_idx, was_cache_hit)`.
    pub fn acquire(&mut self, digest128: [u8; 16]) -> (u32, bool) {
        self.clock = self.clock.wrapping_add(1);
        let now = self.clock;
        // 1. Check hit
        for (i, slot) in self.slots.iter_mut().enumerate() {
            if let Some((d, ts)) = slot
                && *d == digest128
            {
                *ts = now;
                self.hits += 1;
                return (TABLE_SPELL_LRU_BASE + i as u32, true);
            }
        }
        self.misses += 1;
        // 2. Find empty slot or oldest LRU victim
        let mut victim = 0usize;
        let mut oldest = u64::MAX;
        for (i, slot) in self.slots.iter().enumerate() {
            match slot {
                None => {
                    victim = i;
                    break;
                }
                Some((_, ts)) => {
                    if *ts < oldest {
                        oldest = *ts;
                        victim = i;
                    }
                }
            }
        }
        self.slots[victim] = Some((digest128, now));
        (TABLE_SPELL_LRU_BASE + victim as u32, false)
    }

    pub fn active_count(&self) -> usize {
        self.slots.iter().filter(|s| s.is_some()).count()
    }
}

impl Default for SpellLruTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Non-wrapping coalescing free-list block allocator replacing the legacy wrapping `BumpArena`.
/// Never silently overwrites live allocations; returns `None` cleanly on exhaustion.
#[derive(Clone, Debug)]
pub struct FreeListHeap {
    capacity: usize,
    /// Sorted free spans `(offset, len)`.
    free: Vec<(usize, usize)>,
}

impl FreeListHeap {
    pub fn new(capacity: usize) -> Self {
        let mut free = Vec::with_capacity(64);
        if capacity > 0 {
            free.push((0, capacity));
        }
        Self { capacity, free }
    }

    /// Allocates a power-of-2 `align`-aligned block of `size` bytes (returns `None` on invalid align or OOM).
    pub fn alloc(&mut self, size: usize, align: usize) -> Option<usize> {
        if align == 0 || !align.is_power_of_two() {
            return None;
        }
        let a = align.max(8);
        let need = size.max(8);
        for i in 0..self.free.len() {
            let (start, len) = self.free[i];
            let aligned = start.checked_add(a - 1)? & !(a - 1);
            let pad = aligned - start;
            let total = pad.checked_add(need)?;
            if total <= len {
                let tail_start = aligned.checked_add(need)?;
                let tail_len = (start + len) - tail_start;
                if pad == 0 && tail_len == 0 {
                    self.free.remove(i);
                } else if pad == 0 {
                    self.free[i] = (tail_start, tail_len);
                } else if tail_len == 0 {
                    self.free[i] = (start, pad);
                } else {
                    self.free[i] = (start, pad);
                    self.free.insert(i + 1, (tail_start, tail_len));
                }
                return Some(aligned);
            }
        }
        None
    }

    /// Frees a previously allocated block and coalesces adjacent free spans (rejects OOB/double-free/overlap).
    pub fn dealloc(&mut self, offset: usize, size: usize) {
        let len = size.max(8);
        let Some(end) = offset.checked_add(len) else {
            return;
        };
        if offset >= self.capacity || end > self.capacity {
            return;
        }
        let pos = self.free.partition_point(|&(s, _)| s < offset);
        // Reject overlap / double-free with adjacent free spans.
        if pos > 0 && self.free[pos - 1].0 + self.free[pos - 1].1 > offset {
            return;
        }
        if pos < self.free.len() && end > self.free[pos].0 {
            return;
        }
        self.free.insert(pos, (offset, len));
        // Coalesce right
        if pos + 1 < self.free.len() && self.free[pos].0 + self.free[pos].1 == self.free[pos + 1].0 {
            self.free[pos].1 += self.free[pos + 1].1;
            self.free.remove(pos + 1);
        }
        // Coalesce left
        if pos > 0 && self.free[pos - 1].0 + self.free[pos - 1].1 == self.free[pos].0 {
            self.free[pos - 1].1 += self.free[pos].1;
            self.free.remove(pos);
        }
    }

    pub fn free_bytes(&self) -> usize {
        self.free.iter().map(|&(_, l)| l).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spell_lru_handles_10000_compiles_with_zero_slot_leaks() {
        let mut lru = SpellLruTable::new();
        for i in 0u32..10_000 {
            let mut d = [0u8; 16];
            d[0..4].copy_from_slice(&(i % 200).to_le_bytes());
            let (slot, _) = lru.acquire(d);
            assert!((TABLE_SPELL_LRU_BASE..TABLE_SPELL_LRU_BASE + TABLE_SPELL_LRU_CAP).contains(&slot));
        }
        assert_eq!(lru.active_count(), TABLE_SPELL_LRU_CAP as usize);
    }

    #[test]
    fn free_list_never_wraps_and_coalesces_fully() {
        let mut heap = FreeListHeap::new(1024);
        let a = heap.alloc(400, 16).unwrap();
        let b = heap.alloc(400, 16).unwrap();
        assert!(a + 400 <= b);
        // Must return None (not wrap over `a`!)
        assert_eq!(heap.alloc(400, 16), None);
        heap.dealloc(a, 400);
        heap.dealloc(b, 400);
        assert_eq!(heap.free_bytes(), 1024);
        assert_eq!(heap.alloc(1024, 8), Some(0));
    }
}
