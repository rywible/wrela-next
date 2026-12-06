//! Declarative `PHASE` FrameGraph -> Fixed `~12`-Op `DECK` GPU Command Ring Builder
//! (`docs/plans/tape-native-architecture.md` §5.2 & Stage 1).
//!
//! Performs Bernstein-checked dispatch bounds clamping (`<= 65535` Core WebGPU workgroups per dim)
//! and builds deterministic 8-word command packets (`wrela_isa::gpu_ring::RingCmd`).

use alloc::vec::Vec;
use wrela_isa::gpu_ring::{DispatchUbo, RingCmd, cmd, encode_ring};

/// Core WebGPU 1.0 hard ceiling on `dispatchWorkgroups` per dimension.
pub const MAX_WORKGROUPS_PER_DIM: u32 = 65_535;

/// Declarative per-frame `DECK` GPU Command Ring builder.
#[derive(Clone, Debug, Default)]
pub struct FrameGraphBuilder {
    pub cmds: Vec<RingCmd>,
    pub ubos: Vec<DispatchUbo>,
    pub ping_pong_parity: u32,
}

impl FrameGraphBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn begin(&mut self) {
        self.cmds.clear();
        self.ubos.clear();
        self.ping_pong_parity = 0;
    }

    /// Allocates a dynamic-offset `DispatchUbo` slot and returns its slot index.
    pub fn push_ubo(&mut self, ubo: DispatchUbo) -> u32 {
        let slot = self.ubos.len() as u32;
        self.ubos.push(ubo);
        slot
    }

    pub fn upload_slab(&mut self, slab_id: u32, dst_off: u32, src_ptr: u32, len: u32) {
        if len > 0 {
            self.cmds.push(RingCmd::new(cmd::UPLOAD_SLAB, [slab_id, dst_off, src_ptr, len, 0, 0, 0]));
        }
    }

    pub fn copy_buf_to_tex3d(
        &mut self,
        tex_id: u32,
        src_off: u32,
        bytes_per_row: u32,
        rows_per_img: u32,
        origin: [u32; 3],
        extent: [u32; 3],
    ) {
        let oy_oz = (origin[1] & 0xFFFF) | ((origin[2] & 0xFFFF) << 16);
        let whd = (extent[0] & 0x3FF) | ((extent[1] & 0x3FF) << 10) | ((extent[2] & 0x3FF) << 20);
        self.cmds.push(RingCmd::new(
            cmd::COPY_BUF_TO_TEX3D,
            [tex_id, src_off, bytes_per_row, rows_per_img, origin[0], oy_oz, whd],
        ));
    }

    pub fn set_frame_ubo(&mut self, src_ptr: u32, byte_len: u32) {
        self.cmds.push(RingCmd::new(cmd::SET_FRAME_UBO, [src_ptr, byte_len, 0, 0, 0, 0, 0]));
    }

    /// Schedules a fixed `DECK` WGSL VM tier (`0..=4`) with Core WebGPU clamped dispatch counts.
    pub fn pass_vm(
        &mut self,
        tier: u32,
        ubo: DispatchUbo,
        gx: u32,
        gy: u32,
        gz: u32,
        swap_ping_pong: bool,
        label_id: u32,
    ) {
        let slot = self.push_ubo(ubo);
        let cx = gx.min(MAX_WORKGROUPS_PER_DIM);
        let cy = gy.min(MAX_WORKGROUPS_PER_DIM);
        let cz = gz.min(MAX_WORKGROUPS_PER_DIM);
        if swap_ping_pong {
            self.ping_pong_parity ^= 1;
        }
        self.cmds.push(RingCmd::new(
            cmd::DISPATCH_VM,
            [tier, slot, cx, cy, cz, self.ping_pong_parity, label_id],
        ));
    }

    /// Schedules fixed `deck_trace.wgsl` silicon hook (`entry: 0=march, 1=shadow, 2=mpm`).
    pub fn pass_trace(
        &mut self,
        entry: u32,
        ubo: DispatchUbo,
        gx: u32,
        gy: u32,
        gz: u32,
        swap_ping_pong: bool,
        label_id: u32,
    ) {
        let slot = self.push_ubo(ubo);
        if swap_ping_pong {
            self.ping_pong_parity ^= 1;
        }
        self.cmds.push(RingCmd::new(
            cmd::DISPATCH_TRACE,
            [
                entry,
                slot,
                gx.min(MAX_WORKGROUPS_PER_DIM),
                gy.min(MAX_WORKGROUPS_PER_DIM),
                gz.min(MAX_WORKGROUPS_PER_DIM),
                self.ping_pong_parity,
                label_id,
            ],
        ));
    }

    /// Schedules fixed `deck_visbuf.wgsl` render pass (`pipe: 0=vis_box, 1=vis_plane, 2=vis_grain`).
    pub fn pass_visbuf(
        &mut self,
        pipe: u32,
        vertex_count: u32,
        instance_count: u32,
        clear_flags: u32,
        ubo: DispatchUbo,
        label_id: u32,
    ) {
        let slot = self.push_ubo(ubo);
        self.cmds.push(RingCmd::new(
            cmd::DRAW_VISBUF,
            [pipe, vertex_count, instance_count, 0, clear_flags, slot, label_id],
        ));
    }

    pub fn present(&mut self, width: u32, height: u32, hdr_flag: u32, src_slab_off: u32) {
        self.cmds.push(RingCmd::new(cmd::PRESENT, [width, height, hdr_flag, src_slab_off, 0, 0, 0]));
    }

    pub fn readback_slab(&mut self, slab_id: u32, src_off: u32, byte_len: u32, req_id: u32) {
        self.cmds.push(RingCmd::new(cmd::READBACK_SLAB, [slab_id, src_off, byte_len, req_id, 0, 0, 0]));
    }

    /// Encodes the command ring into flat `u32` words for `wgpu` / `web/host.ts` execution.
    pub fn commit(&self) -> Vec<u32> {
        encode_ring(&self.cmds)
    }
}
