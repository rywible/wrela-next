//! Live Profile-Guided Optimization (`.wprof`) feedback loop.
//!
//! Consumes settled per-kernel GPU execution profiles (`~/.wrela/pgo.wprof`, or `WRELA_PGO_PROFILE`)
//! captured by `tools/w check`, `tools/w perf`, and `tools/w pgo` (`wrela-host` tallies +
//! `wrela-sim` bottleneck attribution) to guide:
//! - [`crate::reg_pressure::schedule_register_pressure_pgo`]: hardware occupancy knee & real
//!   invocation count per kernel (aggressive `32`-scalar remat for DRAM-bound kernels vs balanced
//!   `48`-scalar budget for ALU-bound kernels).
//! - [`crate::egraph::optimize_execution_with_iters`]: deeper equality saturation (`10` iters) on
//!   profiled hot ALU kernels and lean saturation (`3` iters) on cold setup passes.
//! - [`crate::derive::tape_v3`]: live Tape rematerialization windows and PGO-weighted
//!   [`crate::tape::isa_mine`] superinstruction telemetry across compiled Kinds.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::SystemTime;

/// Primary hardware bottleneck attributed to a GPU kernel by `wrela-sim` / live tallies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bottleneck {
    Alu,
    Dram,
    Launch,
    Unknown,
}

impl Bottleneck {
    pub fn parse(s: &str) -> Self {
        match s.trim().to_ascii_uppercase().as_str() {
            "ALU" => Self::Alu,
            "DRAM" | "MEM" | "TEX" => Self::Dram,
            "LAUNCH" => Self::Launch,
            _ => Self::Unknown,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Alu => "ALU",
            Self::Dram => "DRAM",
            Self::Launch => "LAUNCH",
            Self::Unknown => "UNKNOWN",
        }
    }
}

/// Settled per-kernel runtime profile from a live GPU frame (`tally frame` + `wrela-sim`).
#[derive(Clone, Debug, PartialEq)]
pub struct KernelProfile {
    pub name: String,
    pub alu: u64,
    pub invocations: u64,
    pub mem_bytes: u64,
    pub tex_ops: u64,
    pub l64: u64,
    pub tl: u64,
    pub gpu_ms: f64,
    pub bottleneck: Bottleneck,
}

impl KernelProfile {
    /// True when memory/texture traffic dominates ALU work (`DRAM`-bound or high line-per-ALU ratio).
    pub fn is_dram_bound(&self) -> bool {
        self.bottleneck == Bottleneck::Dram
            || (self.alu > 0 && self.l64.saturating_add(self.tl).saturating_mul(600) > self.alu)
    }

    /// True when this kernel is a hot ALU consumer (`>= 20M` ALU or attributed `ALU` bottleneck).
    pub fn is_hot_alu(&self) -> bool {
        self.alu >= 20_000_000 || (self.bottleneck == Bottleneck::Alu && self.alu >= 5_000_000)
    }

    /// True when this kernel is cold/lightweight (`< 2M` ALU and `< 15k` DRAM lines).
    pub fn is_cold(&self) -> bool {
        self.alu < 2_000_000 && self.l64.saturating_add(self.tl) < 15_000
    }
}

/// Loaded `.wprof` (`wprof 1` or `wprof 2`) profile used by compiler optimization passes.
#[derive(Clone, Debug, Default)]
pub struct Wprof {
    pub version: u32,
    pub scene: String,
    pub kernels: HashMap<String, KernelProfile>,
    pub total_alu: u64,
    pub total_l64: u64,
    /// `wprof 2`: real `--serial` hardware pass timings (ms) by pass label.
    pub hw_pass_ms: BTreeMap<String, f64>,
    /// `wprof 2`: pixels shaded per Kind ID (from override-gated GPU counters).
    pub kind_pixels: BTreeMap<u32, u64>,
    /// `wprof 2`: dynamic Tape opcode-pair counts `(op_a, op_b) -> executions`.
    pub opcode_pairs: BTreeMap<(u32, u32), u64>,
    /// `wprof 2`: BVH/LOD skip hit counters `skip_id -> (taken, total)`.
    pub skip_taken: BTreeMap<u32, (u64, u64)>,
    /// `wprof 2`: hardware-tuned workgroup shape per kernel (`[wx, wy, wz]`, measured `gpu_ms`).
    pub workgroup_shapes: BTreeMap<String, ([u32; 3], f64)>,
    pub source_path: Option<PathBuf>,
}

impl Wprof {
    /// Parses a line-oriented `wprof 1` or `wprof 2` profile text.
    pub fn parse(text: &str) -> Self {
        let mut prof = Self { version: 2, ..Default::default() };
        for raw_line in text.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let mut parts = line.split_whitespace();
            let Some(tag) = parts.next() else { continue };
            match tag {
                "wprof" => {
                    if let Some(v) = parts.next().and_then(|s| s.parse::<u32>().ok()) {
                        prof.version = v;
                    }
                    for kv in parts {
                        if let Some(val) = kv.strip_prefix("scene=") {
                            prof.scene = val.to_string();
                        }
                    }
                }
                "kernel" => {
                    let Some(name) = parts.next() else { continue };
                    let mut kp = KernelProfile {
                        name: name.to_string(),
                        alu: 0,
                        invocations: 0,
                        mem_bytes: 0,
                        tex_ops: 0,
                        l64: 0,
                        tl: 0,
                        gpu_ms: 0.0,
                        bottleneck: Bottleneck::Unknown,
                    };
                    for kv in parts {
                        let Some((k, v)) = kv.split_once('=') else { continue };
                        match k {
                            "alu" => kp.alu = v.parse().unwrap_or(0),
                            "inv" => kp.invocations = v.parse().unwrap_or(0),
                            "mem" => kp.mem_bytes = v.parse().unwrap_or(0),
                            "tex" => kp.tex_ops = v.parse().unwrap_or(0),
                            "l64" => kp.l64 = v.parse().unwrap_or(0),
                            "tl" => kp.tl = v.parse().unwrap_or(0),
                            "gpu_ms" => kp.gpu_ms = v.parse().unwrap_or(0.0),
                            "bottleneck" => kp.bottleneck = Bottleneck::parse(v),
                            _ => {}
                        }
                    }
                    prof.total_alu = prof.total_alu.saturating_add(kp.alu);
                    prof.total_l64 = prof.total_l64.saturating_add(kp.l64);
                    prof.kernels.insert(kp.name.clone(), kp);
                }
                "pass" => {
                    let Some(label) = parts.next() else { continue };
                    let mut ms = 0.0f64;
                    for kv in parts {
                        if let Some(v) = kv.strip_prefix("gpu_ms=") {
                            ms = v.parse().unwrap_or(0.0);
                        }
                    }
                    prof.hw_pass_ms.insert(label.to_string(), ms);
                }
                "kind_pixels" => {
                    if let (Some(k), Some(c)) = (
                        parts.next().and_then(|s| s.parse::<u32>().ok()),
                        parts.next().and_then(|s| s.parse::<u64>().ok()),
                    ) {
                        prof.kind_pixels.insert(k, c);
                    }
                }
                "opcode_pair" => {
                    if let (Some(a), Some(b), Some(c)) = (
                        parts.next().and_then(|s| s.parse::<u32>().ok()),
                        parts.next().and_then(|s| s.parse::<u32>().ok()),
                        parts.next().and_then(|s| s.parse::<u64>().ok()),
                    ) {
                        prof.opcode_pairs.insert((a, b), c);
                    }
                }
                "skip_taken" => {
                    if let (Some(id), Some(taken), Some(total)) = (
                        parts.next().and_then(|s| s.parse::<u32>().ok()),
                        parts.next().and_then(|s| s.parse::<u64>().ok()),
                        parts.next().and_then(|s| s.parse::<u64>().ok()),
                    ) {
                        prof.skip_taken.insert(id, (taken, total));
                    }
                }
                "workgroup" => {
                    let Some(name) = parts.next() else { continue };
                    let wx = parts.next().and_then(|s| s.parse::<u32>().ok()).unwrap_or(8);
                    let wy = parts.next().and_then(|s| s.parse::<u32>().ok()).unwrap_or(8);
                    let wz = parts.next().and_then(|s| s.parse::<u32>().ok()).unwrap_or(1);
                    let mut ms = 0.0f64;
                    for kv in parts {
                        if let Some(v) = kv.strip_prefix("gpu_ms=") {
                            ms = v.parse().unwrap_or(0.0);
                        }
                    }
                    prof.workgroup_shapes.insert(name.to_string(), ([wx, wy, wz], ms));
                }
                _ => {}
            }
        }
        prof
    }

    /// Serializes this profile into canonical deterministic `wprof 2` (or `wprof 1`) text.
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        let ver = if !self.hw_pass_ms.is_empty()
            || !self.kind_pixels.is_empty()
            || !self.opcode_pairs.is_empty()
            || !self.skip_taken.is_empty()
            || !self.workgroup_shapes.is_empty()
        {
            self.version.max(2)
        } else {
            self.version.max(1)
        };
        if self.scene.is_empty() {
            out.push_str(&format!("wprof {ver}\n"));
        } else {
            out.push_str(&format!("wprof {ver} scene={}\n", self.scene));
        }
        let mut names: Vec<&String> = self.kernels.keys().collect();
        names.sort();
        for name in names {
            let k = &self.kernels[name];
            out.push_str(&format!(
                "kernel {} alu={} inv={} mem={} tex={} l64={} tl={} gpu_ms={:.3} bottleneck={}\n",
                k.name,
                k.alu,
                k.invocations,
                k.mem_bytes,
                k.tex_ops,
                k.l64,
                k.tl,
                k.gpu_ms,
                k.bottleneck.as_str(),
            ));
        }
        for (label, ms) in &self.hw_pass_ms {
            out.push_str(&format!("pass {label} gpu_ms={ms:.3}\n"));
        }
        for (kind_id, pixels) in &self.kind_pixels {
            out.push_str(&format!("kind_pixels {kind_id} {pixels}\n"));
        }
        for ((a, b), count) in &self.opcode_pairs {
            out.push_str(&format!("opcode_pair {a} {b} {count}\n"));
        }
        for (id, (taken, total)) in &self.skip_taken {
            out.push_str(&format!("skip_taken {id} {taken} {total}\n"));
        }
        for (name, ([wx, wy, wz], ms)) in &self.workgroup_shapes {
            out.push_str(&format!("workgroup {name} {wx} {wy} {wz} gpu_ms={ms:.3}\n"));
        }
        out
    }

    /// `wprof 2` hardware-weighted superop priority: `kind_pixels * dynamic_exec_count * cost_saved`.
    pub fn hardware_superop_weight(&self, kind_id: u32, op_a: u32, op_b: u32, hw_cost_saved: u32) -> u64 {
        let kp = self.kind_pixels.get(&kind_id).copied().unwrap_or(1).max(1);
        let dyn_exec = self.opcode_pairs.get(&(op_a, op_b)).copied().unwrap_or(1).max(1);
        kp.saturating_mul(dyn_exec).saturating_mul(u64::from(hw_cost_saved.max(1)))
    }

    /// Returns a hardware-tuned workgroup shape for `fn_name` if recorded in `wprof 2` and matching
    /// the declared total invocation count (so workgroup-local logic stays exact).
    pub fn preferred_workgroup(&self, fn_name: &str, declared: [u32; 3]) -> Option<[u32; 3]> {
        let (tuned, _) = self.workgroup_shapes.get(fn_name).or_else(|| {
            self.workgroup_shapes
                .iter()
                .find(|(k, _)| fn_name.ends_with(k.as_str()) || k.ends_with(fn_name))
                .map(|(_, v)| v)
        })?;
        let decl_n = declared[0].saturating_mul(declared[1]).saturating_mul(declared[2]);
        let tuned_n = tuned[0].saturating_mul(tuned[1]).saturating_mul(tuned[2]);
        if decl_n > 0 && decl_n == tuned_n && tuned[0] >= 1 && tuned[1] >= 1 && tuned[2] >= 1 {
            Some(*tuned)
        } else {
            None
        }
    }

    /// Looks up a kernel profile by IR function name (matching exact name, `cover+<name>`, or
    /// `<vert>+<frag>` suffix).
    pub fn kernel(&self, fn_name: &str) -> Option<&KernelProfile> {
        if let Some(k) = self.kernels.get(fn_name) {
            return Some(k);
        }
        let cover_key = format!("cover+{fn_name}");
        if let Some(k) = self.kernels.get(&cover_key) {
            return Some(k);
        }
        // Fallback: match `<vert>+<fn_name>` deterministically (highest ALU if multiple).
        let suffix = format!("+{fn_name}");
        self.kernels
            .values()
            .filter(|k| k.name.ends_with(&suffix))
            .max_by_key(|k| k.alu)
    }

    /// Returns the PGO-guided occupancy knee (live 32-bit scalars/thread) for `fn_name`.
    pub fn remat_knee_for(&self, fn_name: &str) -> u32 {
        let Some(k) = self.kernel(fn_name) else {
            return wrela_sim::oracle::OCCUPANCY_KNEES[0];
        };
        if k.is_dram_bound() {
            wrela_sim::oracle::OCCUPANCY_KNEES[0] // 32 scalars: maximize warp occupancy to hide DRAM latency
        } else if k.is_hot_alu() {
            wrela_sim::oracle::OCCUPANCY_KNEES[1] // 48 scalars: avoid trading registers for extra ALU
        } else {
            wrela_sim::oracle::OCCUPANCY_KNEES[0]
        }
    }

    /// Returns the PGO-guided E-graph saturation iteration budget for `fn_name`.
    pub fn egraph_iters_for(&self, fn_name: &str) -> usize {
        let Some(k) = self.kernel(fn_name) else {
            return crate::egraph::MAX_ITERS;
        };
        if k.is_hot_alu() {
            10
        } else if k.is_cold() {
            3
        } else {
            crate::egraph::MAX_ITERS
        }
    }

    /// Returns `(short_window, long_window)` for Tape v3/v4 zero-arity rematerialization based on
    /// live `finish_binned_cs` bottleneck attribution.
    pub fn tape_remat_windows(&self) -> (usize, usize) {
        let Some(k) = self.kernel("finish_binned_cs") else {
            return (16, 24);
        };
        if k.is_dram_bound() {
            (12, 18)
        } else if k.is_hot_alu() {
            (22, 30)
        } else {
            (16, 24)
        }
    }

    /// Relative dynamic weight for Tape ISA superinstruction mining (`1..=100`).
    pub fn tape_heat_weight(&self, is_distance: bool) -> u64 {
        let key = if is_distance { "light_depths_moving" } else { "finish_binned_cs" };
        match self.kernel(key) {
            Some(k) if k.alu > 0 => (k.alu / 5_000_000).clamp(1, 100),
            _ => 1,
        }
    }

    /// Loads the active `.wprof` profile if present (`WRELA_PGO_PROFILE`, `./.wrela/pgo.wprof`,
    /// or `$HOME/.wrela/pgo.wprof`), cached by `(path, mtime)` so warm daemons reload
    /// automatically whenever `tools/w` updates the profile.
    pub fn load_active() -> Option<Arc<Wprof>> {
        if std::env::var_os("WRELA_NO_PGO").is_some() {
            return None;
        }
        let path = resolve_profile_path()?;
        let mtime = std::fs::metadata(&path).ok().and_then(|m| m.modified().ok());
        static CACHE: OnceLock<Mutex<Option<(PathBuf, Option<SystemTime>, Arc<Wprof>)>>> =
            OnceLock::new();
        let lock = CACHE.get_or_init(|| Mutex::new(None));
        if let Ok(guard) = lock.lock()
            && let Some((cached_path, cached_mt, cached_prof)) = guard.as_ref()
            && *cached_path == path
            && *cached_mt == mtime
        {
            return Some(Arc::clone(cached_prof));
        }
        let text = std::fs::read_to_string(&path).ok()?;
        let mut prof = Self::parse(&text);
        if prof.kernels.is_empty() {
            return None;
        }
        prof.source_path = Some(path.clone());
        let arc = Arc::new(prof);
        if let Ok(mut guard) = lock.lock() {
            *guard = Some((path, mtime, Arc::clone(&arc)));
        }
        Some(arc)
    }
}

fn resolve_profile_path() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("WRELA_PGO_PROFILE") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
        return None;
    }
    let local = Path::new(".wrela/pgo.wprof");
    if local.is_file() {
        return Some(local.to_path_buf());
    }
    if let Some(home) = std::env::var_os("HOME") {
        let user_p = PathBuf::from(home).join(".wrela/pgo.wprof");
        if user_p.is_file() {
            return Some(user_p);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = "\
# Live GPU profile captured by tools/w
wprof 1 scene=21
kernel finish_binned_cs alu=153088057 inv=58880 mem=6455904 tex=467620 l64=88376 tl=46672 gpu_ms=1.260 bottleneck=ALU
kernel cover+lit alu=168224563 inv=57600 mem=22065620 tex=1285523 l64=107176 tl=156408 gpu_ms=0.500 bottleneck=DRAM
kernel light_depths alu=857177 inv=128 mem=197696 tex=155 l64=2715 tl=50 gpu_ms=0.020 bottleneck=LAUNCH
";

    #[test]
    fn parses_roundtrips_and_guides_optimizer_knobs() {
        let p = Wprof::parse(SAMPLE);
        assert_eq!(p.version, 1);
        assert_eq!(p.scene, "21");
        assert_eq!(p.kernels.len(), 3);

        // Exact and `cover+<fn>` suffix lookup.
        let fin = p.kernel("finish_binned_cs").expect("finish_binned_cs");
        assert!(fin.is_hot_alu());
        assert!(!fin.is_dram_bound());
        assert_eq!(p.remat_knee_for("finish_binned_cs"), 48);
        assert_eq!(p.egraph_iters_for("finish_binned_cs"), 10);
        assert_eq!(p.tape_remat_windows(), (22, 30));

        let lit = p.kernel("lit").expect("cover+lit suffix match");
        assert!(lit.is_dram_bound());
        assert_eq!(p.remat_knee_for("lit"), 32);

        let cold = p.kernel("light_depths").expect("light_depths");
        assert!(cold.is_cold());
        assert_eq!(p.egraph_iters_for("light_depths"), 3);

        // Deterministic round-trip.
        let txt = p.to_text();
        let p2 = Wprof::parse(&txt);
        assert_eq!(p2.kernels, p.kernels);
        assert_eq!(p2.scene, p.scene);
    }

    #[test]
    fn wprof2_roundtrips_counters_pass_timings_and_workgroup_shapes() {
        let sample = "\
wprof 2 scene=21
kernel finish_binned_cs alu=153088057 inv=58880 mem=6455904 tex=467620 l64=88376 tl=46672 gpu_ms=1.080 bottleneck=ALU
pass store_finish gpu_ms=1.080
pass store_boxes gpu_ms=2.660
kind_pixels 3 42100
kind_pixels 7 18500
opcode_pair 12 5 94000
opcode_pair 6 4 61000
skip_taken 1 12000 15000
workgroup finish_binned_cs 16 4 1 gpu_ms=0.910
";
        let p = Wprof::parse(sample);
        assert_eq!(p.version, 2);
        assert_eq!(p.hw_pass_ms.get("store_finish"), Some(&1.080));
        assert_eq!(p.kind_pixels.get(&3), Some(&42100));
        assert_eq!(p.opcode_pairs.get(&(12, 5)), Some(&94000));
        assert_eq!(p.skip_taken.get(&1), Some(&(12000, 15000)));
        assert_eq!(p.preferred_workgroup("finish_binned_cs", [8, 8, 1]), Some([16, 4, 1]));
        assert_eq!(p.preferred_workgroup("finish_binned_cs", [64, 2, 1]), None);
        assert!(p.hardware_superop_weight(3, 12, 5, 22) > p.hardware_superop_weight(7, 6, 4, 22));
        let txt1 = p.to_text();
        let p2 = Wprof::parse(&txt1);
        assert_eq!(p2.to_text(), txt1, "wprof 2 serialization must be byte-deterministic");
    }
}
