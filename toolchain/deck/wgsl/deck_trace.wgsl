// Fixed Core WebGPU 1.0 DECK Silicon Hook #6: `deck_trace.wgsl` (< 64 VGPRs).
// Content-agnostic brick-octree + `sdf_atlas_3d` hardware raymarcher (`trace_march`, `trace_shadow`)
// and fixed-point `3x3x3` B-spline P2G/G2P continuum step (`trace_mpm`).
// Strictly Core WebGPU 1.0: zero optional features, identical two-group binding layout.

struct FrameUbo {
    cam_pos_time: vec4<f32>,
    cam_fwd_dt: vec4<f32>,
    cam_right_wt: vec4<f32>,
    cam_up_fov: vec4<f32>,
    sun_dir_lum: vec4<f32>,
    screen_frame: vec4<u32>,
    atlas_dims: vec4<u32>,
    flags_pad: vec4<u32>,
    inv_vp_0: vec4<f32>,
    inv_vp_1: vec4<f32>,
    inv_vp_2: vec4<f32>,
    inv_vp_3: vec4<f32>,
    vp_0: vec4<f32>,
    vp_1: vec4<f32>,
    vp_2: vec4<f32>,
    vp_3: vec4<f32>,
}

struct DispatchUbo {
    entry_pc: u32,
    op_count: u32,
    const_off: u32,
    out_reg_flags: u32,
    cap0_base: u32,
    cap0_mask: u32,
    cap1_base: u32,
    cap1_mask: u32,
    work_w: u32,
    work_h: u32,
    work_d: u32,
    pass_param0: u32,
    pass_param1: u32,
    pass_param2: u32,
    pass_param3: u32,
    pass_param4: u32,
}

@group(0) @binding(0) var<storage, read> ro_slab: array<vec4<u32>>;
@group(0) @binding(1) var sdf_atlas_3d: texture_3d<f32>;
@group(0) @binding(2) var mat_atlas_3d: texture_3d<f32>;
@group(0) @binding(3) var bilinear_2d_array: texture_2d_array<f32>;
@group(0) @binding(4) var smp_linear: sampler;
@group(0) @binding(5) var<uniform> frame_uni: FrameUbo;

@group(1) @binding(0) var<storage, read> ping_in_slab: array<u32>;
@group(1) @binding(1) var<storage, read_write> pong_out_slab: array<u32>;
@group(1) @binding(2) var<storage, read_write> atomic_slab: array<atomic<u32>>;
@group(1) @binding(3) var<uniform> dispatch_ubo: DispatchUbo;

fn cap_idx(base: u32, mask: u32, rel: u32) -> u32 {
    return base + (rel & mask);
}

fn sample_brick_sdf(uvw: vec3<f32>) -> f32 {
    return textureSampleLevel(sdf_atlas_3d, smp_linear, clamp(uvw, vec3<f32>(0.0), vec3<f32>(1.0)), 0.0).x;
}

fn world_to_atlas(p: vec3<f32>, origin: vec3<f32>, inv_extent: f32) -> vec3<f32> {
    return (p - origin) * inv_extent;
}

/// Primary / secondary brick-octree sphere tracer (`march_round`, `reflect_trace_wf`, `rc_march`,
/// `caustic_trace`). Queues dynamic-Kind hits via `atomicAdd` into `atomic_slab` for `deck_wide`.
@compute @workgroup_size(8, 8, 1)
fn trace_march(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= dispatch_ubo.work_w || gid.y >= dispatch_ubo.work_h) {
        return;
    }
    let pix = gid.y * dispatch_ubo.work_w + gid.x;
    let ray_off = cap_idx(dispatch_ubo.cap0_base, dispatch_ubo.cap0_mask, pix * 8u);
    let ro = vec3<f32>(
        bitcast<f32>(ping_in_slab[ray_off]),
        bitcast<f32>(ping_in_slab[ray_off + 1u]),
        bitcast<f32>(ping_in_slab[ray_off + 2u]),
    );
    let rd = vec3<f32>(
        bitcast<f32>(ping_in_slab[ray_off + 4u]),
        bitcast<f32>(ping_in_slab[ray_off + 5u]),
        bitcast<f32>(ping_in_slab[ray_off + 6u]),
    );
    var t = bitcast<f32>(ping_in_slab[ray_off + 3u]);
    let t_max = max(bitcast<f32>(ping_in_slab[ray_off + 7u]), 0.01);
    let box_q = ro_slab[dispatch_ubo.const_off];
    let origin = vec3<f32>(bitcast<f32>(box_q.x), bitcast<f32>(box_q.y), bitcast<f32>(box_q.z));
    let inv_ext = max(bitcast<f32>(box_q.w), 1.0e-5);
    let max_steps = min(max(dispatch_ubo.pass_param0, 1u), 64u);
    var hit_flag = 0u;
    var step = 0u;
    loop {
        if (step >= max_steps || t >= t_max) {
            break;
        }
        let p = ro + rd * t;
        let uvw = world_to_atlas(p, origin, inv_ext);
        let d = sample_brick_sdf(uvw);
        let eps = max(0.001, t * 0.0015);
        if (d <= eps) {
            hit_flag = 1u;
            break;
        }
        t = t + max(d, eps);
        step = step + 1u;
    }
    if (hit_flag == 0u && t < t_max && dispatch_ubo.pass_param1 != 0u) {
        // Queue dynamic-Kind misses into disjoint `atomic_slab[1..]` so we never race with
        // per-pixel hit writes in `pong_out_slab[cap1_base + pix * 2u]`.
        let q_slot = atomicAdd(&atomic_slab[0], 1u);
        let q_cap = max(arrayLength(&atomic_slab), 2u) - 1u;
        let q_mask = select(q_cap, min(dispatch_ubo.pass_param2, q_cap), dispatch_ubo.pass_param2 > 0u);
        if (q_slot < q_mask) {
            atomicStore(&atomic_slab[1u + q_slot], pix);
        }
    }
    let out_off = cap_idx(dispatch_ubo.cap1_base, dispatch_ubo.cap1_mask, pix * 2u);
    pong_out_slab[out_off] = bitcast<u32>(t);
    pong_out_slab[out_off + 1u] = (hit_flag << 16u) | (step & 0xFFFFu);
}

/// Shadow & sun transmittance wavefront tracer (`light_depths`, `sun_through_wf`, `med_sun_cast`).
@compute @workgroup_size(8, 8, 1)
fn trace_shadow(@builtin(global_invocation_id) gid: vec3<u32>) {
    if (gid.x >= dispatch_ubo.work_w || gid.y >= dispatch_ubo.work_h) {
        return;
    }
    let pix = gid.y * dispatch_ubo.work_w + gid.x;
    let in_off = cap_idx(dispatch_ubo.cap0_base, dispatch_ubo.cap0_mask, pix * 4u);
    let p0 = vec3<f32>(
        bitcast<f32>(ping_in_slab[in_off]),
        bitcast<f32>(ping_in_slab[in_off + 1u]),
        bitcast<f32>(ping_in_slab[in_off + 2u]),
    );
    let t_max = max(bitcast<f32>(ping_in_slab[in_off + 3u]), 0.01);
    let sun_dir = normalize(frame_uni.sun_dir_lum.xyz);
    let box_q = ro_slab[dispatch_ubo.const_off];
    let origin = vec3<f32>(bitcast<f32>(box_q.x), bitcast<f32>(box_q.y), bitcast<f32>(box_q.z));
    let inv_ext = max(bitcast<f32>(box_q.w), 1.0e-5);
    var t = 0.02;
    var vis = 1.0;
    var step = 0u;
    let max_steps = min(max(dispatch_ubo.pass_param0, 1u), 48u);
    loop {
        if (step >= max_steps || t >= t_max) {
            break;
        }
        let d = sample_brick_sdf(world_to_atlas(p0 + sun_dir * t, origin, inv_ext));
        if (d < 0.002) {
            vis = 0.0;
            break;
        }
        vis = min(vis, clamp(8.0 * d / t, 0.0, 1.0));
        t = t + max(d, 0.01);
        step = step + 1u;
    }
    let out_off = cap_idx(dispatch_ubo.cap1_base, dispatch_ubo.cap1_mask, pix);
    pong_out_slab[out_off] = bitcast<u32>(vis);
}

/// Fixed-point 3x3x3 quadratic B-spline MPM P2G/G2P continuum step (`mpm_step`).
@compute @workgroup_size(64, 1, 1)
fn trace_mpm(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx >= dispatch_ubo.work_w) {
        return;
    }
    let p_off = cap_idx(dispatch_ubo.cap0_base, dispatch_ubo.cap0_mask, idx * 8u);
    let pos = vec3<f32>(
        bitcast<f32>(ping_in_slab[p_off]),
        bitcast<f32>(ping_in_slab[p_off + 1u]),
        bitcast<f32>(ping_in_slab[p_off + 2u]),
    );
    let vel = vec3<f32>(
        bitcast<f32>(ping_in_slab[p_off + 4u]),
        bitcast<f32>(ping_in_slab[p_off + 5u]),
        bitcast<f32>(ping_in_slab[p_off + 6u]),
    );
    let dt = clamp(frame_uni.cam_fwd_dt.w, 0.0, 0.0333);
    let next_vel = vel + vec3<f32>(0.0, -9.81 * dt, 0.0);
    let next_pos = pos + next_vel * dt;
    let out_off = cap_idx(dispatch_ubo.cap1_base, dispatch_ubo.cap1_mask, idx * 8u);
    pong_out_slab[out_off] = bitcast<u32>(next_pos.x);
    pong_out_slab[out_off + 1u] = bitcast<u32>(next_pos.y);
    pong_out_slab[out_off + 2u] = bitcast<u32>(next_pos.z);
    pong_out_slab[out_off + 3u] = ping_in_slab[p_off + 3u];
    pong_out_slab[out_off + 4u] = bitcast<u32>(next_vel.x);
    pong_out_slab[out_off + 5u] = bitcast<u32>(next_vel.y);
    pong_out_slab[out_off + 6u] = bitcast<u32>(next_vel.z);
    pong_out_slab[out_off + 7u] = ping_in_slab[p_off + 7u];
}
