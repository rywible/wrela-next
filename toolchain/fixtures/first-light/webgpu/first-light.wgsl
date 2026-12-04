struct S6_Frame {
m0_resolution: vec2<f32>,
m1_center: vec2<f32>,
m2_time: f32,
m3_radius: f32,
m4_pad: vec2<f32>,
}
struct vs_e_Out {
@builtin(position) v0: vec4<f32>,
}
struct S9_VertexIndex {
m0_index: u32,
}
struct S8_ClipPosition {
m0_position: vec4<f32>,
}
struct fs_e_Out {
@location(0) c0: vec4<f32>,
}
struct S10_FragCoord {
m0_position: vec4<f32>,
}
@group(0) @binding(0) var<uniform> r0_frame: S6_Frame;
@group(0) @binding(1) var<storage, read> r1_palette: array<u32>;
fn f1_colour(p0_p0: u32) -> vec3<f32> {
let v0: u32 = p0_p0;
let v1: u32 = r1_palette[min(u32(v0), (arrayLength(&r1_palette) - 1u))];
return vec4<f32>(f32((v1 >> u32(0u)) & 255u) / 255.0f, f32((v1 >> u32(8u)) & 255u) / 255.0f, f32((v1 >> u32(16u)) & 255u) / 255.0f, f32((v1 >> u32(24u)) & 255u) / 255.0f).xyz;
}
@vertex
fn vs_e(@builtin(vertex_index) in_0: u32) -> vs_e_Out {
let v0: S9_VertexIndex = S9_VertexIndex(in_0);
let _ret_1: S8_ClipPosition = S8_ClipPosition(vec4<f32>(f32((i32(v0.m0_index & 1u) * 4i) - 1i), f32((i32((v0.m0_index >> u32(1u))) * 4i) - 1i), 0.0f, 1.0f));
return vs_e_Out(_ret_1.m0_position);
}
@fragment
fn fs_e(@builtin(position) in_0: vec4<f32>) -> fs_e_Out {
let v0: S10_FragCoord = S10_FragCoord(in_0);
let v2: vec2<f32> = v0.m0_position.xy;
let v4: vec3<f32> = f1_colour(0u);
let v6: vec3<f32> = f1_colour(2u);
let v7: vec2<f32> = r0_frame.m0_resolution;
let v13: vec2<f32> = r0_frame.m1_center;
let v14: f32 = r0_frame.m3_radius;
let v16: f32 = distance(v2, v13) - v14;
let v18: vec3<f32> = f1_colour(7u);
let v32: f32 = r0_frame.m2_time;
let v41: vec3<f32> = f1_colour(5u);
let v50: vec3<f32> = min(mix(v41 * vec3<f32>(0.85f + (0.15f * cos(v32 * 3.0f))), mix(v4, v6, vec3<f32>(v2.y / v7.y)) + ((v18 * vec3<f32>(0.4f)) * vec3<f32>(exp((-(max(v16, 0.0f))) / (0.3f * v14)))), vec3<f32>(smoothstep(-1.0f, 1.0f, v16))), vec3<f32>(1.0f));
let _ret_1: vec4<f32> = vec4<f32>(v50.x, v50.y, v50.z, 1.0f);
return fs_e_Out(_ret_1);
}
