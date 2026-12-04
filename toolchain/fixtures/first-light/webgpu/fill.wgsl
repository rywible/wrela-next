struct S3_Params {
m0_step: u32,
m1_count: u32,
m2_pad: vec2<u32>,
}
@group(0) @binding(0) var<uniform> r0_params: S3_Params;
@group(0) @binding(1) var<storage, read_write> r1_palette: array<u32>;
@compute @workgroup_size(64u, 1u, 1u)
fn fill_e(@builtin(global_invocation_id) in_0: vec3<u32>) {
let v0: vec3<u32> = in_0;
let v4: u32 = r0_params.m1_count;
if ((v0.x >= 4u) && (v0.x < v4)) {
let v8: u32 = r1_palette[min(u32(v0.x % 4u), (arrayLength(&r1_palette) - 1u))];
let v10: u32 = r0_params.m0_step;
r1_palette[min(u32(v0.x), (arrayLength(&r1_palette) - 1u))] = v8 + ((v0.x / 4u) * v10);
}
}
