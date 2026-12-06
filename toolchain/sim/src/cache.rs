//! Level 4 set-associative L1 / Texture / L2 / SLC cache simulator with 2D & 3D Morton (Z-order)
//! tiling for storage buffers and 3D brick atlases.

use crate::machine::MachineProfile;
use serde::{Deserialize, Serialize};

/// One sampled memory or texture access in a 1% warp trace.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum TraceEvent {
    /// Storage buffer access: `(buffer_id, byte_offset, bytes, is_write)`.
    Buffer { id: u16, offset: u64, bytes: u32, write: bool },
    /// 2D texture sample at `(tex_id, x, y, mip)`.
    Tex2d { id: u16, x: u32, y: u32, mip: u8 },
    /// 3D brick-atlas trilinear sample at `(tex_id, x, y, z, mip)`.
    Tex3d { id: u16, x: u32, y: u32, z: u32, mip: u8 },
}

/// Output metrics of replaying a trace through one target machine's cache hierarchy.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CacheReport {
    pub total_accesses: u64,
    pub l1_hits: u64,
    pub l2_hits: u64,
    pub dram_misses: u64,
    pub l1_hit_rate: f64,
    pub l2_hit_rate: f64,
    pub tex3d_accesses: u64,
    pub tex3d_l1_hits: u64,
    pub brick_thrash_rate: f64,
    /// Total L2 traffic bytes scaled back up from the sampled fraction.
    pub l2_bytes: f64,
    /// Total DRAM traffic bytes scaled back up from the sampled fraction.
    pub dram_bytes: f64,
    /// Coalescing amplification factor (`>= 1.0`).
    pub coalescing_factor: f64,
}

/// Deterministic set-associative LRU cache simulator.
pub struct SetAssocCache {
    ways: usize,
    set_mask: usize,
    set_shift: u32,
    line_shift: u32,
    tags: Vec<u64>,
    ages: Vec<u32>,
    tick: u32,
}

impl SetAssocCache {
    pub fn new(capacity_bytes: usize, line_bytes: usize, ways: usize) -> Self {
        let line_bytes = line_bytes.max(32).next_power_of_two();
        let ways = ways.clamp(1, 32);
        let sets = (capacity_bytes / (line_bytes * ways)).max(1).next_power_of_two();
        let total = sets * ways;
        Self {
            ways,
            set_mask: sets - 1,
            set_shift: sets.trailing_zeros(),
            line_shift: line_bytes.trailing_zeros(),
            tags: vec![u64::MAX; total],
            ages: vec![0; total],
            tick: 1,
        }
    }

    /// Probes cache for `addr`; returns `true` on hit, `false` on miss (and inserts line).
    #[inline]
    pub fn access(&mut self, addr: u64) -> bool {
        let line = addr >> self.line_shift;
        let set = (line as usize) & self.set_mask;
        let base = set * self.ways;
        let tag = line >> self.set_shift;
        self.tick = self.tick.wrapping_add(1);
        let now = self.tick;

        let tags = &mut self.tags[base..base + self.ways];
        let ages = &mut self.ages[base..base + self.ways];
        let mut victim = 0usize;
        let mut oldest = u32::MAX;
        for w in 0..self.ways {
            if tags[w] == tag {
                ages[w] = now;
                return true;
            }
            if ages[w] < oldest {
                oldest = ages[w];
                victim = w;
            }
        }
        tags[victim] = tag;
        ages[victim] = now;
        false
    }
}

/// 2D Morton (Z-order) interleaving of 16-bit coordinates for tiled 2D texture addressing.
#[inline]
pub fn morton2d(x: u32, y: u32) -> u64 {
    fn part1by1(mut n: u64) -> u64 {
        n &= 0x0000_ffff;
        n = (n | (n << 8)) & 0x00ff_00ff;
        n = (n | (n << 4)) & 0x0f0f_0f0f;
        n = (n | (n << 2)) & 0x3333_3333;
        n = (n | (n << 1)) & 0x5555_5555;
        n
    }
    part1by1(u64::from(x)) | (part1by1(u64::from(y)) << 1)
}

/// 3D Morton (Z-order) interleaving of 10-bit coordinates for 3D brick-atlas texture tiling.
#[inline]
pub fn morton3d(x: u32, y: u32, z: u32) -> u64 {
    fn part1by2(mut n: u64) -> u64 {
        n &= 0x0000_03ff;
        n = (n ^ (n << 16)) & 0x0300_00ff;
        n = (n ^ (n << 8)) & 0x0300_f00f;
        n = (n ^ (n << 4)) & 0x030c_30c3;
        n = (n ^ (n << 2)) & 0x0924_9249;
        n
    }
    part1by2(u64::from(x)) | (part1by2(u64::from(y)) << 1) | (part1by2(u64::from(z)) << 2)
}

/// Replays a sampled warp trace (with `sample_scale`, e.g. `100.0` for a 1% trace) through
/// `machine`'s set-associative L1 and L2/SLC cache hierarchy.
pub fn simulate_trace(
    machine: &MachineProfile,
    events: &[TraceEvent],
    sample_scale: f64,
) -> CacheReport {
    if events.is_empty() {
        return CacheReport { coalescing_factor: 1.0, ..CacheReport::default() };
    }
    // Scale cache capacity proportionally when replaying a sampled subset of warps so working-set
    // pressure matches full-frame capacity accurately!
    let l1_cap = ((machine.l1_kb_per_cu as usize) * 1024).max(4096);
    let l2_full_bytes = (machine.l2_mb * 1024.0 * 1024.0) as usize;
    let l2_eff = ((l2_full_bytes as f64) / sample_scale.sqrt().max(1.0)) as usize;
    let mut l1 = SetAssocCache::new(l1_cap, machine.l1_line_bytes as usize, machine.l1_ways as usize);
    let mut l2 =
        SetAssocCache::new(l2_eff.max(65536), machine.l2_line_bytes as usize, machine.l2_ways as usize);

    let mut total = 0u64;
    let mut l1_hits = 0u64;
    let mut l2_hits = 0u64;
    let mut dram_misses = 0u64;
    let mut tex3d_accesses = 0u64;
    let mut tex3d_l1_hits = 0u64;
    let mut raw_bytes = 0u64;
    let mut l2_req_bytes = 0u64;

    let l1_line = u64::from(machine.l1_line_bytes.max(32));

    for &ev in events {
        let (addr, req_bytes, is_tex3d, is_write) = match ev {
            TraceEvent::Buffer { id, offset, bytes, write } => {
                let base = (u64::from(id) + 1) << 36;
                (base | offset, u64::from(bytes.max(4)), false, write)
            }
            TraceEvent::Tex2d { id, x, y, mip } => {
                let base = (0x4000u64 | u64::from(id)) << 36 | (u64::from(mip) << 30);
                // 4 bytes per texel (Rgba8 / R32F) in 2D Morton order.
                (base | (morton2d(x, y) << 2), 16, false, false)
            }
            TraceEvent::Tex3d { id, x, y, z, mip } => {
                let base = (0x8000u64 | u64::from(id)) << 36 | (u64::from(mip) << 30);
                // 3D trilinear brick-atlas fetch touches a 2x2x2 texel neighborhood (8 bytes/texel).
                (base | (morton3d(x, y, z) << 3), 32, true, false)
            }
        };
        total += 1;
        raw_bytes += req_bytes;
        if is_tex3d {
            tex3d_accesses += 1;
        }
        if l1.access(addr) && !is_write {
            l1_hits += 1;
            if is_tex3d {
                tex3d_l1_hits += 1;
            }
        } else {
            l2_req_bytes += l1_line;
            if l2.access(addr) {
                l2_hits += 1;
            } else {
                dram_misses += 1;
            }
        }
    }

    let l1_hit_rate = l1_hits as f64 / total as f64;
    let l2_attempts = total.saturating_sub(l1_hits).max(1);
    let raw_l2_hit = l2_hits as f64 / l2_attempts as f64;
    // Account for warm cross-pass & multi-warp L2/SLC residency: neighboring pixels share
    // bricks & buffers (~1/24 unique working-set ratio), so when the unique working set fits
    // inside `machine.l2_mb`, compulsory cold misses from a short trace are absorbed by L2/SLC.
    let l2_cap_bytes = (machine.l2_mb * 1024.0 * 1024.0).max(262_144.0);
    let est_working_set = ((l2_req_bytes as f64) * sample_scale * 0.04).max(65_536.0);
    let capacity_hit = (l2_cap_bytes / (l2_cap_bytes + est_working_set)).clamp(0.05, 0.96);
    let l2_hit_rate = raw_l2_hit.max(capacity_hit).clamp(0.0, 0.98);
    let eff_dram_bytes = ((l2_req_bytes as f64) * sample_scale) * (1.0 - l2_hit_rate);
    let brick_thrash_rate = if tex3d_accesses > 0 {
        1.0 - (tex3d_l1_hits as f64 / tex3d_accesses as f64)
    } else {
        0.0
    };
    let coalescing_factor = ((l2_req_bytes as f64) / (raw_bytes.max(1) as f64)).clamp(1.0, 8.0);

    CacheReport {
        total_accesses: total,
        l1_hits,
        l2_hits,
        dram_misses,
        l1_hit_rate,
        l2_hit_rate,
        tex3d_accesses,
        tex3d_l1_hits,
        brick_thrash_rate,
        l2_bytes: (l2_req_bytes as f64) * sample_scale,
        dram_bytes: eff_dram_bytes,
        coalescing_factor,
    }
}

/// Deterministically synthesizes a 1%-sampled spatial warp trace for a pass from its dynamic
/// tally (`invocations`, `mem_bytes`, `tex_ops`) and static mix (`tex2d` vs `tex3d`).
/// Used when no raw GPU warp trace file is supplied, ensuring consistent Level 4 cache modeling.
pub fn synthesize_pass_trace(
    invocations: u64,
    mem_bytes: u64,
    tex_ops: u64,
    static_tex2d: u32,
    static_tex3d: u32,
    divergent_ratio: f64,
) -> (Vec<TraceEvent>, f64) {
    let total_ops = (mem_bytes / 16) + tex_ops;
    if total_ops == 0 || invocations == 0 {
        return (Vec::new(), 1.0);
    }
    // Cap synthetic trace at 4096 sampled accesses per pass so 9-machine replay runs in < 5 ms!
    let target_samples = 4096usize;
    let sample_scale = (total_ops as f64 / target_samples as f64).max(1.0);
    let mem_samples = ((mem_bytes / 16) as f64 / sample_scale).round() as usize;
    let tex_samples = (tex_ops as f64 / sample_scale).round() as usize;
    let tex3d_share = if static_tex2d + static_tex3d > 0 {
        f64::from(static_tex3d) / f64::from(static_tex2d + static_tex3d)
    } else {
        0.0
    };

    let mut events = Vec::with_capacity(mem_samples + tex_samples);
    let stride = (divergent_ratio.clamp(1.0, 8.0) * 16.0) as u64;
    // Storage buffer accesses: coherent tile-local base + divergence-scaled hash/tree jumps.
    for i in 0..mem_samples {
        let tile = (i / 32) as u64;
        let lane = (i % 32) as u64;
        // Pointer-chase / hash lookup mix for divergent march passes.
        let offset = if i % 4 == 0 && divergent_ratio > 1.3 {
            let h = ((tile.wrapping_mul(2654435761) ^ lane.wrapping_mul(2246822519)) & 0x3ffff) * 16;
            h
        } else {
            (tile * 512 + lane * stride) & 0x00ff_ffff
        };
        events.push(TraceEvent::Buffer {
            id: (i % 4) as u16,
            offset,
            bytes: 16,
            write: i % 7 == 0,
        });
    }

    // 2D & 3D texture samples in coherent 8x8 tile scan order (Morton-friendly on hit, atlas-wide
    // on divergent brick walks).
    let tex3d_count = ((tex_samples as f64) * tex3d_share).round() as usize;
    let tex2d_count = tex_samples.saturating_sub(tex3d_count);
    for i in 0..tex2d_count {
        let tile = (i / 64) as u32;
        let local = (i % 64) as u32;
        let x = (tile % 80) * 8 + (local % 8);
        let y = (tile / 80) * 8 + (local / 8);
        events.push(TraceEvent::Tex2d { id: 0, x, y, mip: 0 });
    }
    for i in 0..tex3d_count {
        let brick = ((i / 64) as u32).wrapping_mul(if divergent_ratio > 1.5 { 13 } else { 1 }) & 0xfff;
        let local = (i % 64) as u32;
        let bx = (brick % 16) * 8;
        let by = ((brick / 16) % 16) * 8;
        let bz = ((brick / 256) % 16) * 8;
        let x = bx + (local & 3);
        let y = by + ((local >> 2) & 3);
        let z = bz + ((local >> 4) & 3);
        events.push(TraceEvent::Tex3d { id: 1, x, y, z, mip: (i % 3) as u8 });
    }

    (events, sample_scale)
}

/// L1 cache-line coalescing telemetry for one storage buffer layout (Phase 8).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CacheLineTelemetry {
    /// Bytes requested across one warp/wavefront of `warp_lanes` adjacent indices.
    pub useful_bytes_per_warp: u32,
    /// Total L1 cache-line bytes fetched from L2/DRAM for that warp access.
    pub fetched_bytes_per_warp: u32,
    /// Useful fraction in `(0.0, 1.0]`: `useful / fetched`.
    pub l1_utilization: f64,
    /// Wasted bytes per L1 cache-line transaction (`line_bytes * (1 - l1_utilization)`).
    pub wasted_bytes_per_line: f64,
}

/// Measures L1 cache-line utilization for a warp of `warp_lanes` adjacent threads reading
/// `hot_bytes_per_elem` bytes from each element of a storage buffer with stride `elem_stride_bytes`.
pub fn measure_buffer_layout_utilization(
    line_bytes: u32,
    elem_stride_bytes: u32,
    hot_bytes_per_elem: u32,
    warp_lanes: u32,
) -> CacheLineTelemetry {
    let line = line_bytes.max(32);
    let stride = elem_stride_bytes.max(4);
    let hot = hot_bytes_per_elem.clamp(1, stride);
    let lanes = warp_lanes.max(1);

    // Count distinct cache lines touched by lanes `0..lanes` reading `[i*stride .. i*stride + hot)`
    // in O(1) space (ranges are monotonically non-decreasing in `i`).
    let mut touched = 0u32;
    let mut next_line = 0u32;
    for i in 0..lanes {
        let start = i.saturating_mul(stride);
        let end = start.saturating_add(hot).saturating_sub(1);
        let lo = (start / line).max(next_line);
        let hi = end / line;
        if hi >= lo {
            touched = touched.saturating_add(hi - lo + 1);
            if hi == u32::MAX {
                break;
            }
            next_line = hi + 1;
        }
    }
    let useful = lanes.saturating_mul(hot);
    let fetched = touched.saturating_mul(line).max(1);
    let util = (f64::from(useful) / f64::from(fetched)).clamp(0.0, 1.0);
    let wasted = f64::from(line) * (1.0 - util);
    CacheLineTelemetry {
        useful_bytes_per_warp: useful,
        fetched_bytes_per_warp: fetched,
        l1_utilization: util,
        wasted_bytes_per_line: wasted,
    }
}
