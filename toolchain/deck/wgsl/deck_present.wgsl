// Fixed Core WebGPU 1.0 DECK Silicon Hook #8: `deck_present.wgsl`.
// Fullscreen-triangle swapchain present pipeline decoding `rgb9e5` or `rgba8` from `ping_in_slab`
// (or `bilinear_2d_array` layer 0) to the swapchain render target with ACES-like filmic curve.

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

struct PresentUbo {
    width: u32,
    height: u32,
    hdr_flag: u32,
    src_slab_off: u32,
}

@group(0) @binding(0) var<storage, read> present_slab: array<u32>;
@group(0) @binding(3) var bilinear_2d_array: texture_2d_array<f32>;
@group(0) @binding(4) var smp_linear: sampler;
@group(0) @binding(5) var<uniform> frame_uni: FrameUbo;
@group(1) @binding(0) var<storage, read> frame_pixels: array<u32>;
@group(1) @binding(3) var<uniform> present_uni: PresentUbo;

struct PresentOut {
    @builtin(position) pos: vec4<f32>,
    @location(0) uv: vec2<f32>,
}

@vertex
fn present_vs(@builtin(vertex_index) vid: u32) -> PresentOut {
    let x = select(-1.0, 3.0, vid == 1u);
    let y = select(-1.0, 3.0, vid == 2u);
    var out: PresentOut;
    out.pos = vec4<f32>(x, y, 0.0, 1.0);
    out.uv = vec2<f32>(x * 0.5 + 0.5, 0.5 - y * 0.5);
    return out;
}

fn unpack_rgb9e5(p: u32) -> vec3<f32> {
    let e = i32((p >> 27u) & 31u) - 24;
    let scale = exp2(f32(e));
    let r = f32(p & 511u) * scale;
    let g = f32((p >> 9u) & 511u) * scale;
    let b = f32((p >> 18u) & 511u) * scale;
    return vec3<f32>(r, g, b);
}

fn linear_to_srgb(c: vec3<f32>) -> vec3<f32> {
    let clamped = clamp(c, vec3<f32>(0.0), vec3<f32>(1.0));
    let lo = clamped * 12.92;
    let hi = 1.055 * pow(max(clamped, vec3<f32>(1.0e-6)), vec3<f32>(1.0 / 2.4)) - 0.055;
    return select(hi, lo, clamped <= vec3<f32>(0.0031308));
}

@fragment
fn present_fs(in: PresentOut) -> @location(0) vec4<f32> {
    let w = max(present_uni.width, 1u);
    let h = max(present_uni.height, 1u);
    let px = min(u32(clamp(in.uv.x, 0.0, 0.999999) * f32(w)), w - 1u);
    let py = min(u32(clamp(in.uv.y, 0.0, 0.999999) * f32(h)), h - 1u);
    let word = frame_pixels[present_uni.src_slab_off + py * w + px];
    if (present_uni.hdr_flag == 2u) {
        // Direct RGBA8 passthrough (already sRGB).
        return unpack4x8unorm(word);
    }
    let lin = unpack_rgb9e5(word);
    if (present_uni.hdr_flag == 1u) {
        return vec4<f32>(lin, 1.0);
    }
    let mapped = (lin * (2.51 * lin + 0.03)) / (lin * (2.43 * lin + 0.59) + 0.14);
    return vec4<f32>(linear_to_srgb(mapped), 1.0);
}
