//! Fixed `~12`-Opcode `DECK` GPU Command Ring ABI (`docs/plans/tape-native-architecture.md` §5.2).
//!
//! Replaces WRCS v14 + manifest v16 with one tiny, static, Core WebGPU 1.0 command ring shared
//! identically between `toolchain/deck/`, `toolchain/gpu/`, `toolchain/host/`, and `web/host.ts`.
//!
//! Every command packet is a fixed 8-word (`32 B`) record `[op, arg0, arg1, arg2, arg3, arg4, arg5, arg6]`
//! so decoding requires zero heap allocations and runs identically in Rust and TypeScript.

use alloc::vec::Vec;

/// Size of one GPU Command Ring command record in `u32` words (`32` bytes).
pub const RING_CMD_WORDS: usize = 8;
/// Dynamic-offset alignment for `@group(1) @binding(3)` `DispatchUbo` (Core WebGPU 1.0 `256 B`).
pub const DISPATCH_UBO_STRIDE: u32 = 256;
/// Fixed `FrameUbo` size in bytes (`@group(0) @binding(5)`, `256 B`).
pub const FRAME_UBO_BYTES: usize = 256;

/// Fixed `~12`-op `DECK` GPU Command Ring opcodes.
pub mod cmd {
    pub const NOP: u32 = 0;
    /// Upload bytes from `deck.wasm` linear memory into a GPU slab:
    /// `[slab_id, dst_byte_off, src_wasm_ptr, byte_len, 0, 0, 0]`.
    pub const UPLOAD_SLAB: u32 = 1;
    /// Copy brick data from `pong_out_slab` into `sdf_atlas_3d` or `mat_atlas_3d`:
    /// `[tex_id (0=sdf_3d, 1=mat_3d), src_byte_off, bytes_per_row, rows_per_img, ox, oy_oz_packed, w_h_d_packed]`.
    pub const COPY_BUF_TO_TEX3D: u32 = 2;
    /// Copy 2D slice from slab into `bilinear_2d_array` (`layer`):
    /// `[layer, src_byte_off, bytes_per_row, ox, oy, w, h]`.
    pub const COPY_BUF_TO_TEX2D_ARR: u32 = 3;
    /// Update `frame_uni` (`@group(0) @binding(5)`) from `deck.wasm` pointer:
    /// `[src_wasm_ptr, byte_len, 0, 0, 0, 0, 0]`.
    pub const SET_FRAME_UBO: u32 = 4;
    /// Dispatch one of the `5` fixed `DECK` WGSL VM tiers (`tier: 0..=4`):
    /// `[tier, ubo_slot, gx, gy, gz, ping_pong_swap, label_id]`.
    pub const DISPATCH_VM: u32 = 5;
    /// Indirectly dispatch one of the `5` fixed `DECK` WGSL VM tiers using `indirect_args`:
    /// `[tier, ubo_slot, indirect_byte_off, ping_pong_swap, label_id, 0, 0]`.
    pub const DISPATCH_VM_INDIRECT: u32 = 6;
    /// Dispatch fixed `deck_trace.wgsl` silicon hook (`entry: 0=march, 1=shadow, 2=mpm`):
    /// `[entry, ubo_slot, gx, gy, gz, ping_pong_swap, label_id]`.
    pub const DISPATCH_TRACE: u32 = 7;
    /// Render pass on `deck_visbuf.wgsl` (`pipe: 0=vis_box, 1=vis_plane, 2=vis_grain`):
    /// `[pipe, vertex_count, instance_count, first_vertex, clear_flags, ubo_slot, label_id]`.
    pub const DRAW_VISBUF: u32 = 8;
    /// Present final frame via `deck_present.wgsl` fullscreen triangle:
    /// `[width, height, hdr_flag, src_slab_off, 0, 0, 0]`.
    pub const PRESENT: u32 = 9;
    /// Copy byte range between GPU slabs:
    /// `[src_slab, src_off, dst_slab, dst_off, byte_len, 0, 0]`.
    pub const COPY_SLAB: u32 = 10;
    /// Clear a GPU slab byte range to zero:
    /// `[slab_id, dst_off, byte_len, 0, 0, 0, 0]`.
    pub const CLEAR_SLAB: u32 = 11;
    /// Stage slab bytes for host/CPU readback (`req_id`):
    /// `[slab_id, src_off, byte_len, req_id, 0, 0, 0]`.
    pub const READBACK_SLAB: u32 = 12;
}

/// Logical GPU slab IDs in the Core WebGPU 1.0 two-group binding layout.
pub mod slab {
    pub const RO_WORLD: u32 = 0;       // @group(0) @binding(0)
    pub const PING_A: u32 = 1;         // @group(1) @binding(0/1)
    pub const PONG_B: u32 = 2;         // @group(1) @binding(1/0)
    pub const ATOMIC_MISC: u32 = 3;    // @group(1) @binding(2)
    pub const INDIRECT_ARGS: u32 = 4;  // @group(1) @binding(2) in deck_admin only
    pub const DISPATCH_UBO: u32 = 5;   // @group(1) @binding(3) dynamic uniform
}

/// Fixed VM tier indices matching the `5` generated `deck_*.wgsl` modules.
pub mod tier {
    pub const MICRO12: u32 = 0;
    pub const FAST32: u32 = 1;
    pub const TILE: u32 = 2;
    pub const WIDE: u32 = 3;
    pub const ADMIN: u32 = 4;
}

/// Fixed `deck_visbuf.wgsl` pipeline indices (`3` pipelines sharing `Targets2<Rg32Uint, Rg32Uint> + Depth32Float`).
pub mod vis_pipe {
    pub const VIS_BOX: u32 = 0;
    pub const VIS_PLANE: u32 = 1;
    pub const VIS_GRAIN: u32 = 2;
}

/// Per-dispatch uniform payload matching WGSL `struct DispatchUbo` (`@group(1) @binding(3)`).
/// Padded to `64 B` (placed at `DISPATCH_UBO_STRIDE = 256 B` slots).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DispatchUbo {
    pub entry_pc: u32,
    pub op_count: u32,
    pub const_off: u32,
    pub out_reg_flags: u32,
    pub cap0_base: u32,
    pub cap0_mask: u32,
    pub cap1_base: u32,
    pub cap1_mask: u32,
    pub work_w: u32,
    pub work_h: u32,
    pub work_d: u32,
    pub pass_param0: u32,
    pub pass_param1: u32,
    pub pass_param2: u32,
    pub pass_param3: u32,
    pub pass_param4: u32,
}

impl DispatchUbo {
    pub fn to_words(&self) -> [u32; 16] {
        [
            self.entry_pc,
            self.op_count,
            self.const_off,
            self.out_reg_flags,
            self.cap0_base,
            self.cap0_mask,
            self.cap1_base,
            self.cap1_mask,
            self.work_w,
            self.work_h,
            self.work_d,
            self.pass_param0,
            self.pass_param1,
            self.pass_param2,
            self.pass_param3,
            self.pass_param4,
        ]
    }
}

/// One encoded 8-word (`32 B`) GPU Command Ring record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingCmd {
    pub op: u32,
    pub args: [u32; 7],
}

impl RingCmd {
    #[inline]
    pub const fn new(op: u32, args: [u32; 7]) -> Self {
        Self { op, args }
    }

    #[inline]
    pub const fn to_words(self) -> [u32; RING_CMD_WORDS] {
        [
            self.op,
            self.args[0],
            self.args[1],
            self.args[2],
            self.args[3],
            self.args[4],
            self.args[5],
            self.args[6],
        ]
    }

    #[inline]
    pub const fn from_words(w: [u32; RING_CMD_WORDS]) -> Self {
        Self { op: w[0], args: [w[1], w[2], w[3], w[4], w[5], w[6], w[7]] }
    }
}

/// Encodes a slice of [`RingCmd`] into a flat `u32` ring buffer (`count` header word + commands).
pub fn encode_ring(cmds: &[RingCmd]) -> Vec<u32> {
    let mut out = Vec::with_capacity(1 + cmds.len() * RING_CMD_WORDS);
    out.push(cmds.len() as u32);
    for &c in cmds {
        out.extend_from_slice(&c.to_words());
    }
    out
}

/// Decodes a flat `u32` ring buffer back into [`RingCmd`] entries.
pub fn decode_ring(words: &[u32]) -> Option<Vec<RingCmd>> {
    let &count = words.first()?;
    let need = 1usize.checked_add((count as usize).checked_mul(RING_CMD_WORDS)?)?;
    if words.len() < need {
        return None;
    }
    let mut out = Vec::with_capacity(count as usize);
    for i in 0..(count as usize) {
        let o = 1 + i * RING_CMD_WORDS;
        let mut arr = [0u32; RING_CMD_WORDS];
        arr.copy_from_slice(&words[o..o + RING_CMD_WORDS]);
        out.push(RingCmd::from_words(arr));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gpu_ring_roundtrip() {
        let cmds = [
            RingCmd::new(cmd::SET_FRAME_UBO, [0, 256, 0, 0, 0, 0, 0]),
            RingCmd::new(cmd::DISPATCH_VM, [tier::MICRO12, 0, 8, 8, 1, 0, 1]),
            RingCmd::new(cmd::DRAW_VISBUF, [vis_pipe::VIS_BOX, 36, 128, 0, 1, 1, 2]),
            RingCmd::new(cmd::PRESENT, [640, 360, 0, 0, 0, 0, 0]),
        ];
        let enc = encode_ring(&cmds);
        let dec = decode_ring(&enc).expect("decode ring");
        assert_eq!(dec, cmds);
    }
}
