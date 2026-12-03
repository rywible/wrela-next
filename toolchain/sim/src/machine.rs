//! Machine profiles (`tools/machines/*.json`) describing target GPU architectures across
//! TBDR (Apple M4 Air/Pro) and IMR (Intel Xe/Arc, AMD RDNA2, NVIDIA RTX/T4/L4/A100).

use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MachineProfile {
    pub name: String,
    pub display_name: String,
    pub vendor: String,
    pub architecture: String, // "tbdr" or "imr"
    pub compute_units: u32,
    pub clock_ghz: f64,
    pub wave_width: u32,
    pub max_waves_per_cu: u32,
    pub reg_file_kb_per_cu: u32,
    pub alu_f32_per_cu_cycle: f64,
    pub alu_f16_per_cu_cycle: f64,
    pub sfu_per_cu_cycle: f64,
    pub tex_2d_per_cu_cycle: f64,
    pub tex_3d_per_cu_cycle: f64,
    pub rop_pixels_per_cycle: f64,
    pub l1_kb_per_cu: u32,
    pub l1_line_bytes: u32,
    pub l1_ways: u32,
    pub l1_latency_cycles: f64,
    pub l2_mb: f64,
    pub l2_line_bytes: u32,
    pub l2_ways: u32,
    pub l2_bw_gbps: f64,
    pub l2_latency_cycles: f64,
    pub dram_bw_gbps: f64,
    pub dram_latency_cycles: f64,
    pub tile_width: u32,
    pub tile_height: u32,
    pub tile_mem_bytes_per_pixel: u32,
    pub launch_overhead_us: f64,
    pub barrier_overhead_us: f64,
    #[serde(default = "default_one")]
    pub calibration_scale: f64,
}

fn default_one() -> f64 {
    1.0
}

impl MachineProfile {
    pub fn is_tbdr(&self) -> bool {
        self.architecture.eq_ignore_ascii_case("tbdr")
    }

    /// Peak F32 operations per microsecond across the whole GPU.
    pub fn alu_f32_ops_per_us(&self) -> f64 {
        f64::from(self.compute_units) * self.alu_f32_per_cu_cycle * self.clock_ghz * 1000.0
    }

    /// Peak F16 operations per microsecond across the whole GPU.
    pub fn alu_f16_ops_per_us(&self) -> f64 {
        f64::from(self.compute_units) * self.alu_f16_per_cu_cycle * self.clock_ghz * 1000.0
    }

    /// Peak SFU operations per microsecond across the whole GPU.
    pub fn sfu_ops_per_us(&self) -> f64 {
        f64::from(self.compute_units) * self.sfu_per_cu_cycle * self.clock_ghz * 1000.0
    }

    /// Peak 2D bilinear texture samples per microsecond.
    pub fn tex2d_ops_per_us(&self) -> f64 {
        f64::from(self.compute_units) * self.tex_2d_per_cu_cycle * self.clock_ghz * 1000.0
    }

    /// Peak 3D trilinear texture samples per microsecond.
    pub fn tex3d_ops_per_us(&self) -> f64 {
        f64::from(self.compute_units) * self.tex_3d_per_cu_cycle * self.clock_ghz * 1000.0
    }

    /// Peak ROP pixels per microsecond.
    pub fn rop_pixels_per_us(&self) -> f64 {
        self.rop_pixels_per_cycle * self.clock_ghz * 1000.0
    }

    /// L2 bandwidth in bytes per microsecond.
    pub fn l2_bytes_per_us(&self) -> f64 {
        self.l2_bw_gbps * 1000.0
    }

    /// DRAM bandwidth in bytes per microsecond.
    pub fn dram_bytes_per_us(&self) -> f64 {
        self.dram_bw_gbps * 1000.0
    }

    /// Cycles per microsecond (`clock_ghz * 1000`).
    pub fn cycles_per_us(&self) -> f64 {
        self.clock_ghz * 1000.0
    }
}

pub fn load_machines(dir: &Path) -> Result<Vec<MachineProfile>, String> {
    let mut out = Vec::new();
    let rd = std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read machines dir `{}`: {e}", dir.display()))?;
    for ent in rd.flatten() {
        let p = ent.path();
        if p.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }
        let text = std::fs::read_to_string(&p)
            .map_err(|e| format!("cannot read `{}`: {e}", p.display()))?;
        let prof: MachineProfile = serde_json::from_str(&text)
            .map_err(|e| format!("invalid machine profile `{}`: {e}", p.display()))?;
        out.push(prof);
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    if out.is_empty() {
        return Err(format!("no machine JSON profiles found in `{}`", dir.display()));
    }
    Ok(out)
}
