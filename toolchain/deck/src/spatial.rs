//! Native `#![no_std]` Morton-Code / AABB Spatial Index (`SPATIAL_UPDATE`, `SPATIAL_QUERY`,
//! `SPATIAL_QUERY_MASK`, `docs/plans/tape-native-architecture.md` §5.1.4 & Stage 1).

use alloc::vec::Vec;

/// One spatial entry stored in the `DECK` Morton-sorted BVH/overlap index.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SpatialEntry {
    pub id: u32,
    pub mask: u32,
    pub lo: [f32; 3],
    pub hi: [f32; 3],
    pub morton: u32,
}

#[inline]
fn part1by2(mut n: u32) -> u32 {
    n &= 0x0000_03FF;
    n = (n ^ (n << 16)) & 0xFF00_00FF;
    n = (n ^ (n << 8)) & 0x0300_F00F;
    n = (n ^ (n << 4)) & 0x030C_30C3;
    n = (n ^ (n << 2)) & 0x0924_9249;
    n
}

/// 30-bit 3D Morton code (Z-order curve) over quantized world coordinates in `[-512, 512]`.
#[inline]
pub fn morton3d(p: [f32; 3]) -> u32 {
    let q = |v: f32| -> u32 {
        let t = ((v + 512.0) * (1023.0 / 1024.0)).clamp(0.0, 1023.0);
        t as u32
    };
    part1by2(q(p[0])) | (part1by2(q(p[1])) << 1) | (part1by2(q(p[2])) << 2)
}

#[inline]
fn aabb_overlap(a_lo: [f32; 3], a_hi: [f32; 3], b_lo: [f32; 3], b_hi: [f32; 3]) -> bool {
    a_lo[0] <= b_hi[0]
        && a_hi[0] >= b_lo[0]
        && a_lo[1] <= b_hi[1]
        && a_hi[1] >= b_lo[1]
        && a_lo[2] <= b_hi[2]
        && a_hi[2] >= b_lo[2]
}

/// Deterministic Morton-ordered spatial index with capability-masked queries.
#[derive(Clone, Debug, Default)]
pub struct SpatialIndex {
    entries: Vec<SpatialEntry>,
    dirty: bool,
}

impl SpatialIndex {
    pub fn new() -> Self {
        Self { entries: Vec::new(), dirty: false }
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        self.dirty = false;
    }

    /// Inserts or updates entity `id` with AABB `[lo, hi]` and capability `mask`.
    pub fn update(&mut self, id: u32, mask: u32, lo: [f32; 3], hi: [f32; 3]) {
        let center = [
            0.5 * (lo[0] + hi[0]),
            0.5 * (lo[1] + hi[1]),
            0.5 * (lo[2] + hi[2]),
        ];
        let morton = morton3d(center);
        if let Some(e) = self.entries.iter_mut().find(|e| e.id == id) {
            e.mask = mask;
            e.lo = lo;
            e.hi = hi;
            e.morton = morton;
        } else {
            self.entries.push(SpatialEntry { id, mask, lo, hi, morton });
        }
        self.dirty = true;
    }

    /// Removes entity `id` from the spatial index.
    pub fn remove(&mut self, id: u32) {
        if let Some(pos) = self.entries.iter().position(|e| e.id == id) {
            self.entries.swap_remove(pos);
            self.dirty = true;
        }
    }

    fn ensure_sorted(&mut self) {
        if self.dirty {
            self.entries.sort_unstable_by_key(|e| (e.morton, e.id));
            self.dirty = false;
        }
    }

    /// Queries all entity IDs whose AABB overlaps `[lo, hi]` and `(entry.mask & req_mask) != 0`.
    pub fn query_mask(&mut self, lo: [f32; 3], hi: [f32; 3], req_mask: u32, out: &mut Vec<u32>) {
        self.ensure_sorted();
        out.clear();
        for e in &self.entries {
            if (req_mask == 0 || (e.mask & req_mask) != 0) && aabb_overlap(e.lo, e.hi, lo, hi) {
                out.push(e.id);
            }
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spatial_morton_query_and_mask_filter() {
        let mut idx = SpatialIndex::new();
        idx.update(1, 0b01, [0.0, 0.0, 0.0], [1.0, 1.0, 1.0]);
        idx.update(2, 0b10, [0.5, 0.5, 0.5], [2.0, 2.0, 2.0]);
        idx.update(3, 0b01, [10.0, 10.0, 10.0], [12.0, 12.0, 12.0]);
        let mut hits = Vec::new();
        idx.query_mask([0.2, 0.2, 0.2], [0.8, 0.8, 0.8], 0, &mut hits);
        assert_eq!(hits, alloc::vec![1, 2]);
        idx.query_mask([0.2, 0.2, 0.2], [0.8, 0.8, 0.8], 0b10, &mut hits);
        assert_eq!(hits, alloc::vec![2]);
    }
}
