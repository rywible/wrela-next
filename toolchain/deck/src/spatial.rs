//! Native `#![no_std]` Morton-Code / AABB Spatial Index (`SPATIAL_UPDATE`, `SPATIAL_QUERY`,
//! `SPATIAL_QUERY_MASK`, `docs/plans/tape-native-architecture.md` §5.1.4 & Stage 1).

use alloc::collections::BTreeMap;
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

#[derive(Clone, Copy, Debug)]
struct BvhNode {
    lo: [f32; 3],
    hi: [f32; 3],
    mask_or: u32,
    /// When `count > 0`, leaf covering `entries[left..left+count]`. Otherwise internal with children `left` and `right`.
    left: u32,
    right: u32,
    count: u32,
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

/// Deterministic Morton-ordered LBVH spatial index with `O(log N)` updates & capability-masked queries.
#[derive(Clone, Debug, Default)]
pub struct SpatialIndex {
    entries: Vec<SpatialEntry>,
    id_to_idx: BTreeMap<u32, usize>,
    nodes: Vec<BvhNode>,
    dirty: bool,
}

impl SpatialIndex {
    pub fn new() -> Self {
        Self { entries: Vec::new(), id_to_idx: BTreeMap::new(), nodes: Vec::new(), dirty: false }
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        self.id_to_idx.clear();
        self.nodes.clear();
        self.dirty = false;
    }

    /// Inserts or updates entity `id` with AABB `[lo, hi]` and capability `mask` in `O(log N)`.
    pub fn update(&mut self, id: u32, mask: u32, lo: [f32; 3], hi: [f32; 3]) {
        let center = [
            0.5 * (lo[0] + hi[0]),
            0.5 * (lo[1] + hi[1]),
            0.5 * (lo[2] + hi[2]),
        ];
        let morton = morton3d(center);
        if let Some(&idx) = self.id_to_idx.get(&id) {
            let e = &mut self.entries[idx];
            e.mask = mask;
            e.lo = lo;
            e.hi = hi;
            e.morton = morton;
        } else {
            let idx = self.entries.len();
            self.entries.push(SpatialEntry { id, mask, lo, hi, morton });
            self.id_to_idx.insert(id, idx);
        }
        self.dirty = true;
    }

    /// Removes entity `id` from the spatial index in `O(log N)`.
    pub fn remove(&mut self, id: u32) {
        if let Some(pos) = self.id_to_idx.remove(&id) {
            self.entries.swap_remove(pos);
            if pos < self.entries.len() {
                let moved_id = self.entries[pos].id;
                self.id_to_idx.insert(moved_id, pos);
            }
            self.dirty = true;
        }
    }

    fn build_node(entries: &[SpatialEntry], nodes: &mut Vec<BvhNode>, start: usize, end: usize) -> u32 {
        let count = end - start;
        let mut lo = [f32::INFINITY; 3];
        let mut hi = [f32::NEG_INFINITY; 3];
        let mut mask_or = 0u32;
        for e in &entries[start..end] {
            for k in 0..3 {
                if e.lo[k] < lo[k] { lo[k] = e.lo[k]; }
                if e.hi[k] > hi[k] { hi[k] = e.hi[k]; }
            }
            mask_or |= e.mask;
        }
        let my_idx = nodes.len() as u32;
        if count <= 4 {
            nodes.push(BvhNode { lo, hi, mask_or, left: start as u32, right: 0, count: count as u32 });
            return my_idx;
        }
        nodes.push(BvhNode { lo, hi, mask_or, left: 0, right: 0, count: 0 });
        let mid = start + count / 2;
        let left = Self::build_node(entries, nodes, start, mid);
        let right = Self::build_node(entries, nodes, mid, end);
        nodes[my_idx as usize].left = left;
        nodes[my_idx as usize].right = right;
        my_idx
    }

    fn ensure_bvh(&mut self) {
        if !self.dirty {
            return;
        }
        self.entries.sort_unstable_by_key(|e| (e.morton, e.id));
        self.id_to_idx.clear();
        for (i, e) in self.entries.iter().enumerate() {
            self.id_to_idx.insert(e.id, i);
        }
        self.nodes.clear();
        if !self.entries.is_empty() {
            self.nodes.reserve(self.entries.len());
            Self::build_node(&self.entries, &mut self.nodes, 0, self.entries.len());
        }
        self.dirty = false;
    }

    /// Queries all entity IDs whose AABB overlaps `[lo, hi]` and `(entry.mask & req_mask) != 0`.
    pub fn query_mask(&mut self, lo: [f32; 3], hi: [f32; 3], req_mask: u32, out: &mut Vec<u32>) {
        self.ensure_bvh();
        out.clear();
        if self.nodes.is_empty() {
            return;
        }
        let mut stack = [0u32; 64];
        let mut sp = 1usize;
        stack[0] = 0;
        while sp > 0 {
            sp -= 1;
            let n = self.nodes[stack[sp] as usize];
            if (req_mask != 0 && (n.mask_or & req_mask) == 0) || !aabb_overlap(n.lo, n.hi, lo, hi) {
                continue;
            }
            if n.count > 0 {
                let s = n.left as usize;
                for e in &self.entries[s..s + n.count as usize] {
                    if (req_mask == 0 || (e.mask & req_mask) != 0) && aabb_overlap(e.lo, e.hi, lo, hi) {
                        out.push(e.id);
                    }
                }
            } else if sp + 2 <= stack.len() {
                stack[sp] = n.right;
                stack[sp + 1] = n.left;
                sp += 2;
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
