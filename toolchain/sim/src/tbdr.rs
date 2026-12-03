//! Level 4 TBDR 32x32 tile-memory spill simulator and IMR render-target traffic model.

use crate::machine::MachineProfile;
use wrela_abi::manifest::RenderTarget;

#[derive(Clone, Copy, Debug, Default)]
pub struct RenderTraffic {
    /// Bytes per pixel across all color + depth attachments of this render pass.
    pub attachment_bytes_per_pixel: u32,
    /// True if a TBDR GPU (M4 Air/Pro) overflows on-chip tile memory and spills to DRAM.
    pub tile_spill: bool,
    /// Additional DRAM bytes incurred by render-target load/store or TBDR tile spills.
    pub dram_bytes: f64,
    /// Additional L2 bytes incurred by IMR render-target traffic.
    pub l2_bytes: f64,
}

fn format_bytes(fmt: &str) -> u32 {
    match fmt {
        "r8unorm" | "r8uint" => 1,
        "rg8unorm" | "r16float" | "r16uint" => 2,
        "rgba8unorm" | "bgra8unorm" | "rgba8uint" | "rg16float" | "r32float" | "r32uint" => 4,
        "rgba16float" | "rg32float" | "rgba16uint" => 8,
        "rgba32float" | "rgba32uint" => 16,
        _ => 4,
    }
}

pub fn render_target_bytes_per_pixel(target: &RenderTarget) -> u32 {
    let color: u32 = target.colors.iter().flatten().map(|c| format_bytes(c.info().name)).sum();
    let depth: u32 = if target.depth { 4 } else { 0 };
    color + depth
}

/// Models render-target memory traffic for `pixels` shaded fragments on `machine`.
///
/// - On **TBDR** (Apple M4): transient attachments fitting within `tile_mem_bytes_per_pixel`
///   stay on-chip (0 DRAM bytes for transient load/store, only final resolved store). If
///   `attachment_bytes_per_pixel > tile_mem_bytes_per_pixel`, the tile spills to DRAM!
/// - On **IMR** (NVIDIA/AMD/Intel): every color + depth attachment hits L2 and spills to DRAM
///   whenever the working framebuffer exceeds L2 capacity.
pub fn simulate_render_traffic(
    machine: &MachineProfile,
    targets: &[RenderTarget],
    pixels: u64,
    transient: bool,
) -> RenderTraffic {
    if targets.is_empty() || pixels == 0 {
        return RenderTraffic::default();
    }
    let bpp = targets.iter().map(render_target_bytes_per_pixel).max().unwrap_or(4);
    let fb_bytes = (pixels as f64) * f64::from(bpp);

    if machine.is_tbdr() {
        let cap = machine.tile_mem_bytes_per_pixel.max(16);
        if bpp > cap {
            // Tile memory overflow: spills excess bytes out and back in per tile.
            let spill_bpp = bpp - cap;
            let dram_bytes = (pixels as f64) * f64::from(spill_bpp) * 2.0 + fb_bytes;
            RenderTraffic {
                attachment_bytes_per_pixel: bpp,
                tile_spill: true,
                dram_bytes,
                l2_bytes: dram_bytes,
            }
        } else {
            // Fits in 32x32 on-chip tile memory: 0 DRAM traffic for transient passes, 1x store otherwise.
            let dram_bytes = if transient { 0.0 } else { fb_bytes };
            RenderTraffic {
                attachment_bytes_per_pixel: bpp,
                tile_spill: false,
                dram_bytes,
                l2_bytes: dram_bytes,
            }
        }
    } else {
        // IMR: read-modify-write color + depth through L2/DRAM.
        let l2_cap = machine.l2_mb * 1024.0 * 1024.0;
        let dram_miss_frac = if fb_bytes <= l2_cap * 0.6 {
            0.25
        } else {
            (1.0 - (l2_cap * 0.5 / fb_bytes)).clamp(0.35, 1.0)
        };
        let l2_bytes = fb_bytes * 2.0;
        let dram_bytes = l2_bytes * dram_miss_frac;
        RenderTraffic {
            attachment_bytes_per_pixel: bpp,
            tile_spill: false,
            dram_bytes,
            l2_bytes,
        }
    }
}
