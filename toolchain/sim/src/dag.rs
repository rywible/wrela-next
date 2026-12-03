//! Level 3 + Level 4 Barrier-DAG critical-path simulator combining roofline units, wave
//! quantization, Level 2 occupancy, Level 4 cache & latency hiding, and TBDR/IMR traffic.

use crate::cache::{self, TraceEvent};
use crate::machine::MachineProfile;
use crate::scheduler;
use crate::tbdr;
use crate::vendor::{self, ObservedVendorStats};
use serde::{Deserialize, Serialize};
use wrela_abi::manifest::{BindingKind, Pipeline, Stage, StaticCost};

#[derive(Clone, Copy, Default)]
struct PassAccess {
    reads_buf: bool,
    writes_buf: bool,
    reads_tex2d: bool,
    writes_tex2d: bool,
    reads_tex3d: bool,
    writes_tex3d: bool,
}

impl PassAccess {
    fn of(p: Option<&Pipeline>) -> Self {
        let Some(p) = p else {
            return Self {
                reads_buf: true,
                writes_buf: true,
                reads_tex2d: false,
                writes_tex2d: false,
                reads_tex3d: false,
                writes_tex3d: false,
            };
        };
        let mut a = Self::default();
        if matches!(p.stage, Stage::Render { .. }) {
            a.writes_tex2d = true;
        }
        for b in &p.bindings {
            match b.kind {
                BindingKind::Read => a.reads_buf = true,
                BindingKind::ReadWrite => {
                    a.reads_buf = true;
                    a.writes_buf = true;
                }
                BindingKind::Texture
                | BindingKind::DepthTexture
                | BindingKind::TextureArray
                | BindingKind::TextureCube
                | BindingKind::DepthTextureArray => a.reads_tex2d = true,
                BindingKind::StorageTexture | BindingKind::StorageTextureArray => {
                    a.writes_tex2d = true;
                }
                BindingKind::Texture3d => a.reads_tex3d = true,
                BindingKind::StorageTexture3d => a.writes_tex3d = true,
                BindingKind::Sampler
                | BindingKind::ComparisonSampler
                | BindingKind::NonFilteringSampler => {}
            }
        }
        a
    }

    fn hazards_with(self, next: Self) -> bool {
        let buf = (self.writes_buf && (next.reads_buf || next.writes_buf))
            || (self.reads_buf && next.writes_buf);
        let t2 = (self.writes_tex2d && (next.reads_tex2d || next.writes_tex2d))
            || (self.reads_tex2d && next.writes_tex2d);
        let t3 = (self.writes_tex3d && (next.reads_tex3d || next.writes_tex3d))
            || (self.reads_tex3d && next.writes_tex3d);
        buf || t2 || t3
    }
}

/// Global physical calibration multipliers fit on 3 GPUs and cross-validated on the 4th.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct GlobalCalibration {
    pub alu_scale: f64,
    pub sfu_scale: f64,
    pub tex_scale: f64,
    pub mem_scale: f64,
    pub latency_scale: f64,
    pub launch_scale: f64,
}

impl Default for GlobalCalibration {
    fn default() -> Self {
        Self {
            alu_scale: 1.0,
            sfu_scale: 1.0,
            tex_scale: 1.0,
            mem_scale: 1.0,
            latency_scale: 1.0,
            launch_scale: 1.0,
        }
    }
}

/// Dynamic hardware-independent measurements for one pass in a frame (`--tally` output).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PassTally {
    pub pipeline: String,
    pub work: u64,
    pub invocations: u64,
    pub stream: u64,
    #[serde(default)]
    pub mem_bytes: u64,
    #[serde(default)]
    pub tex_ops: u64,
    #[serde(default)]
    pub atomic_ops: u64,
    /// Real hardware-independent 64-byte cache lines touched across all warps (`--tally`).
    #[serde(default)]
    pub lines_64: u64,
    /// Real hardware-independent 128-byte cache lines touched across all warps (`--tally`).
    #[serde(default)]
    pub lines_128: u64,
    /// Real hardware-independent texture spatial cache-line footprint across all warps (`--tally`).
    #[serde(default)]
    pub tex_lines: u64,
    #[serde(default)]
    pub transient_render: bool,
    /// Optional real 1% warp trace events captured on GPU.
    #[serde(default)]
    pub trace: Vec<TraceEvent>,
    #[serde(default = "default_sample_scale")]
    pub trace_sample_scale: f64,
}

fn default_sample_scale() -> f64 {
    64.0
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PassPrediction {
    pub pipeline: String,
    pub predicted_us: f64,
    pub bottleneck: String,
    pub occupancy: f64,
    pub l1_hit_rate: f64,
    pub l2_hit_rate: f64,
    pub tile_spill: bool,
    pub unit_us: UnitBreakdown,
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct UnitBreakdown {
    pub launch: f64,
    pub alu: f64,
    pub sfu: f64,
    pub tex: f64,
    pub l2: f64,
    pub dram: f64,
    pub rop: f64,
    pub latency: f64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FramePrediction {
    pub machine: String,
    pub display_name: String,
    pub predicted_ms: f64,
    pub predicted_fps: f64,
    /// Sequential pass sum (matches `--serial` active GPU execution time).
    pub serial_ms: f64,
    /// Barrier-DAG critical-path prediction allowing independent under-occupied passes to overlap.
    pub overlap_ms: f64,
    pub top_bottleneck: String,
    pub tile_spills: usize,
    pub passes: Vec<PassPrediction>,
}

/// Simulates one full frame across all tallied passes on `machine`.
pub fn simulate_frame(
    machine: &MachineProfile,
    pipelines: &[Pipeline],
    tallies: &[PassTally],
    observed_vendor: Option<&std::collections::HashMap<String, ObservedVendorStats>>,
    cal: GlobalCalibration,
) -> FramePrediction {
    let mut pass_preds = Vec::with_capacity(tallies.len());
    let mut pass_accesses = Vec::with_capacity(tallies.len());
    let mut total_us = 0.0;
    let mut tile_spills = 0usize;
    let mut bottleneck_weights: std::collections::BTreeMap<&'static str, f64> =
        std::collections::BTreeMap::new();

    // Index pipelines by `(name, occurrence_idx)` so repeated pipeline names match 1-to-1
    // (consistent with `wrela-sim diff`), falling back to occurrence 0 when a pipeline runs
    // multiple times in one frame.
    let mut pipe_counts: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    let mut pipe_by: std::collections::HashMap<(&str, usize), &Pipeline> =
        std::collections::HashMap::new();
    for p in pipelines {
        let idx = *pipe_counts.entry(p.name.as_str()).and_modify(|c| *c += 1).or_insert(0);
        pipe_by.insert((p.name.as_str(), idx), p);
    }
    let mut tally_counts: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();

    for tally in tallies {
        let occ = *tally_counts.entry(tally.pipeline.as_str()).and_modify(|c| *c += 1).or_insert(0);
        let pipe = pipe_by
            .get(&(tally.pipeline.as_str(), occ))
            .or_else(|| pipe_by.get(&(tally.pipeline.as_str(), 0)))
            .copied();
        pass_accesses.push(PassAccess::of(pipe));
        let sc = pipe.and_then(|p| p.static_cost).unwrap_or(StaticCost {
            alu_f32: 64,
            alu_f16: 0,
            sfu: 8,
            alu_int: 16,
            buf_loads: 4,
            buf_stores: 1,
            tex2d: 1,
            tex3d: 0,
            atomics: 0,
            peak_live_scalars: 32,
            non_uniform_branches: 2,
        });
        let kept = pipe.map_or(0, |p| p.kept);
        let obs = observed_vendor.and_then(|m| m.get(&tally.pipeline));
        let vstats = vendor::estimate_vendor_stats(machine, sc, kept, obs);

        // Effective wave count & subgroup divergence amplification (`stream` vs `work`).
        let wave_w = f64::from(machine.wave_width.max(1));
        let waves = (tally.invocations as f64 / wave_w).ceil().max(1.0);
        // Subgroup stream captures branch/loop divergence across lanes!
        let lane_work = tally.work.max(1) as f64;
        let stream_work = if tally.stream > 0 {
            (tally.stream as f64) * wave_w
        } else {
            lane_work
        };
        let eff_work = stream_work.max(lane_work);
        let div_ratio = (eff_work / lane_work).clamp(1.0, 16.0);

        // Split dynamic `eff_work` into ALU / SFU / TEX proportions using Level 1 `StaticCost`.
        let w_alu_f32 = f64::from(sc.alu_f32 + sc.alu_int);
        let w_alu_f16 = f64::from(sc.alu_f16);
        let w_sfu = f64::from(sc.sfu) * 4.0;
        let w_tex = f64::from(sc.tex2d + sc.tex3d) * 16.0;
        let w_mem = f64::from(sc.buf_loads + sc.buf_stores + sc.atomics) * 8.0;
        let w_sum = (w_alu_f32 + w_alu_f16 + w_sfu + w_tex + w_mem).max(1.0);

        let dyn_f32 = eff_work * (w_alu_f32 / w_sum);
        let dyn_f16 = eff_work * (w_alu_f16 / w_sum);
        let dyn_sfu = (eff_work * (w_sfu / w_sum)) / 4.0;

        // Dynamic texture & memory counts (from extended `--tally` when present, else static ratio).
        // Real `--tally` already measures dynamic per-invocation texture ops; do not inflate again.
        let dyn_tex_ops = if tally.tex_ops > 0 || tally.stream > 0 {
            tally.tex_ops as f64
        } else {
            (eff_work * (w_tex / w_sum)) / 16.0
        };
        let tex3d_frac = if sc.tex2d + sc.tex3d > 0 {
            f64::from(sc.tex3d) / f64::from(sc.tex2d + sc.tex3d)
        } else {
            0.0
        };
        let dyn_tex3d = dyn_tex_ops * tex3d_frac;
        let dyn_tex2d = dyn_tex_ops * (1.0 - tex3d_frac);

        let dyn_mem_bytes = if tally.mem_bytes > 0 || tally.stream > 0 {
            tally.mem_bytes
        } else {
            ((eff_work * (w_mem / w_sum)) / 8.0 * 16.0) as u64
        };

        // Level 4 cache simulation:
        // 1. Real sampled address trace (`tally.trace`), OR
        // 2. Real per-warp subgroup coalescing telemetry (`lines_64`, `lines_128`, `tex_lines`)
        //    from `--tally` (directly sensitive to AoS vs SoA and 3D brick-atlas thrashing!), OR
        // 3. Deterministic spatial trace fallback for legacy logs without coalescing counters.
        let cache_rep = if !tally.trace.is_empty() {
            cache::simulate_trace(machine, &tally.trace, tally.trace_sample_scale)
        } else if tally.lines_64 > 0 || tally.lines_128 > 0 || tally.tex_lines > 0 {
            let line_bytes = f64::from(machine.l1_line_bytes.max(32));
            let mem_lines = if machine.l1_line_bytes <= 64 {
                if tally.lines_64 > 0 { tally.lines_64 } else { tally.lines_128 }
            } else if tally.lines_128 > 0 {
                tally.lines_128
            } else {
                tally.lines_64
            };
            let mem_l2_bytes = (mem_lines as f64) * line_bytes;
            let tex_l2_bytes = (tally.tex_lines as f64) * line_bytes.max(64.0);
            let total_l2_bytes = mem_l2_bytes + tex_l2_bytes;

            // Real coalescing amplification: AoS (stride 64B) touches 4x as many cache lines as
            // SoA (stride 16B) for the exact same `mem_bytes`, raising both L2 bytes and L1 misses.
            let ideal_mem_lines = ((dyn_mem_bytes as f64) / line_bytes).max(1.0);
            let mem_coalesce = if mem_lines > 0 {
                ((mem_lines as f64) / ideal_mem_lines).clamp(0.25, 16.0)
            } else {
                1.0
            };
            let tex_thrash = if tally.tex_ops > 0 && tally.tex_lines > 0 {
                ((tally.tex_lines as f64) / (tally.tex_ops as f64)).clamp(0.03, 1.0)
            } else {
                0.25
            };
            let l1_miss_rate = (0.15 * mem_coalesce.min(4.0) + 0.45 * tex_thrash).clamp(0.04, 0.96);
            let l1_hit_rate = 1.0 - l1_miss_rate;

            // Warm L2/SLC residency: `total_l2_bytes` is already warp-coalesced cache-line traffic,
            // so ~20% represents the distinct spatial working set across the pass; worse coalescing
            // inflates unique cache lines touched and increases L2 eviction pressure!
            let l2_cap_bytes = (machine.l2_mb * 1024.0 * 1024.0).max(262_144.0);
            let est_working_set = (total_l2_bytes * 0.20 * mem_coalesce.sqrt()).max(65_536.0);
            let l2_hit_rate = (l2_cap_bytes / (l2_cap_bytes + est_working_set)).clamp(0.05, 0.96);
            let dram_bytes = total_l2_bytes * (1.0 - l2_hit_rate);
            let total_acc = (dyn_mem_bytes / 16) + (dyn_tex_ops as u64);
            let l1_hits = ((total_acc as f64) * l1_hit_rate) as u64;
            let l2_attempts = total_acc.saturating_sub(l1_hits);
            let l2_hits = ((l2_attempts as f64) * l2_hit_rate) as u64;
            cache::CacheReport {
                total_accesses: total_acc,
                l1_hits,
                l2_hits,
                dram_misses: l2_attempts.saturating_sub(l2_hits),
                l1_hit_rate,
                l2_hit_rate,
                tex3d_accesses: dyn_tex3d as u64,
                tex3d_l1_hits: ((dyn_tex3d) * (1.0 - tex_thrash)) as u64,
                brick_thrash_rate: tex_thrash,
                l2_bytes: total_l2_bytes,
                dram_bytes,
                coalescing_factor: mem_coalesce.max(1.0),
            }
        } else {
            let (syn, scale) = cache::synthesize_pass_trace(
                tally.invocations,
                dyn_mem_bytes,
                dyn_tex_ops as u64,
                sc.tex2d,
                sc.tex3d,
                div_ratio,
            );
            cache::simulate_trace(machine, &syn, scale)
        };

        // Level 4 TBDR vs IMR render-target traffic. Multi-attachment render passes are treated
        // as transient unless explicitly overridden, exercising TBDR on-chip tile memory.
        let render_tr = match pipe.map(|p| &p.stage) {
            Some(Stage::Render { targets, .. }) => tbdr::simulate_render_traffic(
                machine,
                targets,
                tally.invocations,
                tally.transient_render || targets.len() > 1,
            ),
            _ => tbdr::RenderTraffic::default(),
        };
        if render_tr.tile_spill {
            tile_spills += 1;
        }

        // Scratch spill traffic into L1/L2/DRAM if `scratch_spill_bytes > 64`:
        // Thread-local stack/spills hit L1 private cache first; only L1 misses reach L2 and only
        // L2 misses reach DRAM. `scratch_spill_bytes` is the static reservation across all paths,
        // so only a fraction is live on a typical invocation.
        let spill_l1_bytes = if vstats.scratch_spill_bytes > 64 {
            (tally.invocations as f64) * f64::from(vstats.scratch_spill_bytes - 64) * 0.10
        } else {
            0.0
        };
        let spill_l2_bytes = spill_l1_bytes * (1.0 - cache_rep.l1_hit_rate);
        let spill_dram_bytes = spill_l2_bytes * (1.0 - cache_rep.l2_hit_rate);

        // Level 3 parallel hardware unit times (us).
        // `machine.tex3d_ops_per_us()` already models the 3D trilinear throughput ratio.
        let t_alu = cal.alu_scale
            * (dyn_f32 / machine.alu_f32_ops_per_us().max(1.0)
                + dyn_f16 / machine.alu_f16_ops_per_us().max(1.0));
        let t_sfu = cal.sfu_scale * (dyn_sfu / machine.sfu_ops_per_us().max(1.0));
        let t_tex = cal.tex_scale
            * (dyn_tex2d / machine.tex2d_ops_per_us().max(1.0)
                + dyn_tex3d / machine.tex3d_ops_per_us().max(1.0));
        let t_l2 = cal.mem_scale
            * ((cache_rep.l2_bytes + render_tr.l2_bytes + spill_l2_bytes)
                / machine.l2_bytes_per_us().max(1.0));
        let t_dram = cal.mem_scale
            * ((cache_rep.dram_bytes + render_tr.dram_bytes + spill_dram_bytes)
                / machine.dram_bytes_per_us().max(1.0));
        let t_rop = if render_tr.attachment_bytes_per_pixel > 0 {
            (tally.invocations as f64) / machine.rop_pixels_per_us().max(1.0)
        } else {
            0.0
        };

        // Level 4 warp-scheduler latency hiding.
        let lat_rep = scheduler::simulate_latency(machine, &vstats, &cache_rep, sc, waves, eff_work);
        let t_latency = cal.latency_scale * lat_rep.stall_us;

        // Wave quantization & CU under-fill penalty applies to chip-wide throughput units
        // (when fewer waves are dispatched than CUs exist, only `min(waves, cus)` CUs execute;
        // partial final batches add tail quantization). Per-CU stall latency (`t_latency`) is
        // already single-CU and must not be scaled by whole-chip CU count.
        let cus = f64::from(machine.compute_units.max(1));
        let active_total = (cus * f64::from(vstats.active_waves_per_cu)).max(1.0);
        let wave_quant = if waves < cus {
            cus / waves.max(1.0)
        } else {
            let batches = (waves / active_total).ceil();
            (batches / (waves / active_total).max(1.0)).clamp(1.0, 2.0)
        };
        // Occupancy factor: low occupancy reduces ability to saturate dual-issue pipelines.
        let occ_factor = 1.0 + 0.35 * (1.0 - vstats.occupancy);

        let t_launch = cal.launch_scale * (machine.launch_overhead_us + machine.barrier_overhead_us);

        let throughput_scale = occ_factor * wave_quant;
        let candidates: [(&'static str, f64); 7] = [
            ("ALU", t_alu * throughput_scale),
            ("SFU", t_sfu * throughput_scale),
            (if tex3d_frac >= 0.4 { "3D_TEX" } else { "2D_TEX" }, t_tex * throughput_scale),
            ("L2_CACHE", t_l2 * throughput_scale),
            (if render_tr.tile_spill { "TILE_SPILL" } else { "DRAM" }, t_dram * throughput_scale),
            ("ROP", t_rop * throughput_scale),
            (if vstats.occupancy < 0.35 { "OCCUPANCY" } else { "LATENCY" }, t_latency * occ_factor),
        ];
        let (mut top_name, mut top_us) = ("LAUNCH", 0.0f64);
        for (name, val) in candidates {
            if val > top_us {
                top_us = val;
                top_name = name;
            }
        }
        let body_us = top_us;
        let pass_us = (t_launch + body_us) * machine.calibration_scale;
        if t_launch > body_us {
            top_name = "LAUNCH";
        }

        *bottleneck_weights.entry(top_name).or_insert(0.0) += pass_us;
        total_us += pass_us;

        pass_preds.push(PassPrediction {
            pipeline: tally.pipeline.clone(),
            predicted_us: pass_us,
            bottleneck: top_name.into(),
            occupancy: vstats.occupancy,
            l1_hit_rate: cache_rep.l1_hit_rate,
            l2_hit_rate: cache_rep.l2_hit_rate,
            tile_spill: render_tr.tile_spill,
            unit_us: UnitBreakdown {
                launch: t_launch,
                alu: t_alu,
                sfu: t_sfu,
                tex: t_tex,
                l2: t_l2,
                dram: t_dram,
                rop: t_rop,
                latency: t_latency,
            },
        });
    }

    let top_bottleneck = bottleneck_weights
        .into_iter()
        .max_by(|a, b| a.1.total_cmp(&b.1))
        .map_or_else(|| "NONE".into(), |(k, _)| k.to_string());
    let serial_ms = total_us / 1000.0;

    // Level 4 Barrier-DAG async overlap model:
    // Adjacent passes with no read/write binding hazard (RAW/WAW/WAR on storage buffers, 2D/3D
    // textures, or render targets) and complementary resource bottlenecks can overlap on async
    // compute/graphics queues, bounded below by the aggregate hardware-unit saturation floor.
    let mut sum_alu = 0.0f64;
    let mut sum_tex = 0.0f64;
    let mut sum_dram = 0.0f64;
    let mut sum_l2 = 0.0f64;
    let mut sum_launch = 0.0f64;
    let mut dag_us = 0.0f64;
    let mut prev_bn = "";
    let mut prev_name = "";
    let mut prev_body = 0.0f64;
    let mut prev_acc: Option<PassAccess> = None;
    for (p, &acc) in pass_preds.iter().zip(&pass_accesses) {
        sum_alu += p.unit_us.alu;
        sum_tex += p.unit_us.tex;
        sum_dram += p.unit_us.dram;
        sum_l2 += p.unit_us.l2;
        sum_launch += p.unit_us.launch;
        let body = (p.predicted_us - p.unit_us.launch).max(0.0);
        let has_hazard = prev_acc.is_none_or(|pa| pa.hazards_with(acc));
        let can_overlap = !has_hazard
            && !prev_name.is_empty()
            && prev_name != p.pipeline
            && prev_bn != p.bottleneck
            && prev_bn != "LAUNCH"
            && p.bottleneck != "LAUNCH";
        let hidden = if can_overlap { 0.35 * body.min(prev_body) } else { 0.0 };
        dag_us += (p.predicted_us - hidden).max(p.unit_us.launch);
        prev_bn = p.bottleneck.as_str();
        prev_name = p.pipeline.as_str();
        prev_body = body;
        prev_acc = Some(acc);
    }
    let hw_floor_us = sum_alu.max(sum_tex).max(sum_dram).max(sum_l2) + 0.5 * sum_launch;
    let overlap_ms = dag_us.max(hw_floor_us).min(total_us) / 1000.0;

    let predicted_ms = serial_ms;
    let predicted_fps = if predicted_ms > 0.001 { 1000.0 / predicted_ms } else { 0.0 };

    FramePrediction {
        machine: machine.name.clone(),
        display_name: machine.display_name.clone(),
        predicted_ms,
        predicted_fps,
        serial_ms,
        overlap_ms,
        top_bottleneck,
        tile_spills,
        passes: pass_preds,
    }
}
