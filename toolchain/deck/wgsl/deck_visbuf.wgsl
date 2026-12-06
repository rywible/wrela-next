// Fixed Core WebGPU 1.0 DECK Silicon Hook #7: `deck_visbuf.wgsl`.
// One WGSL module holding `3` zero-vertex-buffer render pipelines sharing identical
// `Targets2<Rg32Uint, Rg32Uint> + Depth32Float` + Core WebGPU 1.0 `@builtin(frag_depth)` state:
// 1. `vis_box_vs` + `vis_box_fs`     (unifying brick `box` + `joined` articulated bodies)
// 2. `vis_plane_vs` + `vis_plane_fs` (analytic plane / horizon visibility)
// 3. `vis_grain_vs` + `vis_grain_fs` (Targets2-unified micro-grain / particle splats)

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

@group(1) @binding(0) var<storage, read> instance_slab: array<u32>;
@group(1) @binding(3) var<uniform> dispatch_ubo: DispatchUbo;

struct VisVertOut {
    @builtin(position) clip_pos: vec4<f32>,
    @location(0) world_pos: vec3<f32>,
    @location(1) @interpolate(flat) inst_id: u32,
    @location(2) local_uv: vec2<f32>,
}

struct VisFragOut {
    @location(0) place_rg32u: vec2<u32>,
    @location(1) aux_rg32u: vec2<u32>,
    @builtin(frag_depth) depth: f32,
}

fn mul_vp(p: vec3<f32>) -> vec4<f32> {
    let vp = mat4x4<f32>(frame_uni.vp_0, frame_uni.vp_1, frame_uni.vp_2, frame_uni.vp_3);
    return vp * vec4<f32>(p, 1.0);
}

fn cube_corner(vid: u32) -> vec3<f32> {
    // 36-vertex unit cube indices (12 triangles, zero vertex buffer).
    var idx = array<u32, 36>(
        0u, 1u, 2u, 2u, 1u, 3u,
        4u, 6u, 5u, 5u, 6u, 7u,
        0u, 4u, 1u, 1u, 4u, 5u,
        2u, 3u, 6u, 6u, 3u, 7u,
        0u, 2u, 4u, 4u, 2u, 6u,
        1u, 5u, 3u, 3u, 5u, 7u,
    );
    let c = idx[vid % 36u];
    return vec3<f32>(
        select(0.0, 1.0, (c & 1u) != 0u),
        select(0.0, 1.0, (c & 2u) != 0u),
        select(0.0, 1.0, (c & 4u) != 0u),
    );
}

@vertex
fn vis_box_vs(@builtin(vertex_index) vid: u32, @builtin(instance_index) iid: u32) -> VisVertOut {
    let base = dispatch_ubo.cap0_base + (iid * 8u);
    let bmin = vec3<f32>(
        bitcast<f32>(instance_slab[base]),
        bitcast<f32>(instance_slab[base + 1u]),
        bitcast<f32>(instance_slab[base + 2u]),
    );
    let bmax = vec3<f32>(
        bitcast<f32>(instance_slab[base + 4u]),
        bitcast<f32>(instance_slab[base + 5u]),
        bitcast<f32>(instance_slab[base + 6u]),
    );
    let c = cube_corner(vid);
    let wp = mix(bmin, bmax, c);
    var out: VisVertOut;
    out.clip_pos = mul_vp(wp);
    out.world_pos = wp;
    out.inst_id = instance_slab[base + 3u];
    out.local_uv = c.xz;
    return out;
}

@fragment
fn vis_box_fs(in: VisVertOut) -> VisFragOut {
    let ray = in.world_pos - frame_uni.cam_pos_time.xyz;
    let dist = length(ray);
    var out: VisFragOut;
    out.place_rg32u = vec2<u32>(bitcast<u32>(dist), in.inst_id);
    out.aux_rg32u = vec2<u32>(pack2x16float(in.local_uv), dispatch_ubo.pass_param0);
    out.depth = clamp(in.clip_pos.z, 0.0, 1.0);
    return out;
}

@vertex
fn vis_plane_vs(@builtin(vertex_index) vid: u32, @builtin(instance_index) iid: u32) -> VisVertOut {
    let base = dispatch_ubo.cap0_base + (iid * 8u);
    let center = vec3<f32>(
        bitcast<f32>(instance_slab[base]),
        bitcast<f32>(instance_slab[base + 1u]),
        bitcast<f32>(instance_slab[base + 2u]),
    );
    let ext = max(bitcast<f32>(instance_slab[base + 3u]), 1.0);
    let ux = select(-1.0, 1.0, (vid == 1u || vid == 3u || vid == 5u));
    let uz = select(-1.0, 1.0, (vid >= 2u && vid != 3u));
    let wp = center + vec3<f32>(ux * ext, 0.0, uz * ext);
    var out: VisVertOut;
    out.clip_pos = mul_vp(wp);
    out.world_pos = wp;
    out.inst_id = instance_slab[base + 4u];
    out.local_uv = vec2<f32>(ux * 0.5 + 0.5, uz * 0.5 + 0.5);
    return out;
}

@fragment
fn vis_plane_fs(in: VisVertOut) -> VisFragOut {
    let dist = length(in.world_pos - frame_uni.cam_pos_time.xyz);
    var out: VisFragOut;
    out.place_rg32u = vec2<u32>(bitcast<u32>(dist), in.inst_id);
    out.aux_rg32u = vec2<u32>(pack2x16float(in.local_uv), 1u);
    out.depth = clamp(in.clip_pos.z, 0.0, 1.0);
    return out;
}

@vertex
fn vis_grain_vs(@builtin(vertex_index) vid: u32, @builtin(instance_index) iid: u32) -> VisVertOut {
    let base = dispatch_ubo.cap0_base + (iid * 4u);
    let center = vec3<f32>(
        bitcast<f32>(instance_slab[base]),
        bitcast<f32>(instance_slab[base + 1u]),
        bitcast<f32>(instance_slab[base + 2u]),
    );
    let rad = max(bitcast<f32>(instance_slab[base + 3u]), 0.005);
    let qx = select(-1.0, 1.0, (vid == 1u || vid == 3u || vid == 5u));
    let qy = select(-1.0, 1.0, (vid >= 2u && vid != 3u));
    let wp = center + frame_uni.cam_right_wt.xyz * (qx * rad) + frame_uni.cam_up_fov.xyz * (qy * rad);
    var out: VisVertOut;
    out.clip_pos = mul_vp(wp);
    out.world_pos = wp;
    out.inst_id = iid + 1u;
    out.local_uv = vec2<f32>(qx, qy);
    return out;
}

@fragment
fn vis_grain_fs(in: VisVertOut) -> VisFragOut {
    if (dot(in.local_uv, in.local_uv) > 1.0) {
        discard;
    }
    let dist = length(in.world_pos - frame_uni.cam_pos_time.xyz);
    var out: VisFragOut;
    out.place_rg32u = vec2<u32>(bitcast<u32>(dist), in.inst_id | 0x80000000u);
    out.aux_rg32u = vec2<u32>(pack2x16float(in.local_uv), 2u);
    out.depth = clamp(in.clip_pos.z, 0.0, 1.0);
    return out;
}
