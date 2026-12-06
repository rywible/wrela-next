//! Thin Core WebGPU 1.0 `wgpu` Executor for the Fixed `~12`-Op `DECK` GPU Command Ring
//! (`docs/plans/tape-native-architecture.md` §5.2.2 & Stage 1).
//!
//! Compiles strictly the `8` fixed immutable `DECK` WGSL modules under `wgpu::Features::empty()`
//! and `wgpu::Limits::default()` using the canonical two-group binding layout:
//! - `@group(0)` (frame-static): `0: ro_slab`, `1: sdf_atlas_3d`, `2: mat_atlas_3d`,
//!   `3: bilinear_2d_array`, `4: smp_linear`, `5: frame_uni`.
//! - `@group(1)` (per-pass): `0: ping_in_slab`, `1: pong_out_slab`,
//!   `2: atomic_slab` (or `indirect_args` in `deck_admin`), `3: dispatch_ubo` (`256 B` dynamic offset).

use std::sync::mpsc;
use wrela_isa::gpu_ring::{
    DISPATCH_UBO_STRIDE, DispatchUbo, FRAME_UBO_BYTES, RingCmd, cmd, slab, tier, vis_pipe,
};

pub const DECK_MICRO12_WGSL: &str = include_str!("../../deck/wgsl/deck_micro12.wgsl");
pub const DECK_FAST32_WGSL: &str = include_str!("../../deck/wgsl/deck_fast32.wgsl");
pub const DECK_TILE_WGSL: &str = include_str!("../../deck/wgsl/deck_tile.wgsl");
pub const DECK_WIDE_WGSL: &str = include_str!("../../deck/wgsl/deck_wide.wgsl");
pub const DECK_ADMIN_WGSL: &str = include_str!("../../deck/wgsl/deck_admin.wgsl");
pub const DECK_TRACE_WGSL: &str = include_str!("../../deck/wgsl/deck_trace.wgsl");
pub const DECK_VISBUF_WGSL: &str = include_str!("../../deck/wgsl/deck_visbuf.wgsl");
pub const DECK_PRESENT_WGSL: &str = include_str!("../../deck/wgsl/deck_present.wgsl");

/// Total fixed `DECK` WGSL modules compiled into the shell (`<= 8`).
pub const DECK_WGSL_MODULE_COUNT: usize = 8;

/// Live Core WebGPU 1.0 `DECK` GPU ring executor backed by `wgpu`.
pub struct DeckGpuExecutor {
    device: wgpu::Device,
    queue: wgpu::Queue,
    ro_slab: wgpu::Buffer,
    ping_a: wgpu::Buffer,
    pong_b: wgpu::Buffer,
    atomic_slab: wgpu::Buffer,
    indirect_args: wgpu::Buffer,
    frame_ubo: wgpu::Buffer,
    dispatch_ubo: wgpu::Buffer,
    sdf_atlas_3d: wgpu::Texture,
    mat_atlas_3d: wgpu::Texture,
    bilinear_2d_array: wgpu::Texture,
    vis_color0: wgpu::Texture,
    vis_color1: wgpu::Texture,
    vis_depth: wgpu::Texture,
    present_tex: wgpu::Texture,
    bg0: wgpu::BindGroup,
    bg1_ab: wgpu::BindGroup,
    bg1_ba: wgpu::BindGroup,
    bg1_admin_ab: wgpu::BindGroup,
    bg1_admin_ba: wgpu::BindGroup,
    bg1_vis_a: wgpu::BindGroup,
    bg1_vis_b: wgpu::BindGroup,
    vm_pipelines: [wgpu::ComputePipeline; 5],
    trace_pipelines: [wgpu::ComputePipeline; 3],
    vis_pipelines: [wgpu::RenderPipeline; 3],
    present_pipeline: wgpu::RenderPipeline,
    width: u32,
    height: u32,
}

fn block_on_simple<F: std::future::Future>(f: F) -> F::Output {
    use std::pin::pin;
    use std::sync::Arc;
    use std::task::{Context, Poll, Wake, Waker};
    struct W(std::thread::Thread);
    impl Wake for W {
        fn wake(self: Arc<Self>) {
            self.0.unpark();
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.0.unpark();
        }
    }
    let waker = Waker::from(Arc::new(W(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut fut = pin!(f);
    loop {
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(v) => return v,
            Poll::Pending => std::thread::park(),
        }
    }
}

impl DeckGpuExecutor {
    /// Opens a strict Core WebGPU 1.0 `wgpu::Device` (`Features::empty()`, `Limits::default()`)
    /// and compiles all `8` fixed `DECK` WGSL modules once.
    pub fn new(width: u32, height: u32) -> crate::Result<Self> {
        let w = width.max(1);
        let h = height.max(1);
        let instance = wgpu::Instance::default();
        let adapter = block_on_simple(instance.request_adapter(&wgpu::RequestAdapterOptions {
            power_preference: wgpu::PowerPreference::HighPerformance,
            compatible_surface: None,
            force_fallback_adapter: false,
            ..Default::default()
        }))
        .map_err(|e| crate::Error(format!("deck_ring: no GPU adapter: {e}")))?;

        let (device, queue) = block_on_simple(adapter.request_device(&wgpu::DeviceDescriptor {
            label: Some("deck-core-webgpu"),
            required_features: wgpu::Features::empty(),
            required_limits: wgpu::Limits::default(),
            experimental_features: wgpu::ExperimentalFeatures::disabled(),
            memory_hints: wgpu::MemoryHints::Performance,
            trace: wgpu::Trace::Off,
        }))
        .map_err(|e| crate::Error(format!("deck_ring: request_device failed: {e}")))?;

        let slab_bytes = 4 * 1024 * 1024u64; // 4 MiB per slab (<= 128 MiB Core limit)
        let mk_buf = |label, size, usage| {
            device.create_buffer(&wgpu::BufferDescriptor {
                label: Some(label),
                size,
                usage,
                mapped_at_creation: false,
            })
        };
        let rw_usage = wgpu::BufferUsages::STORAGE
            | wgpu::BufferUsages::COPY_DST
            | wgpu::BufferUsages::COPY_SRC;
        let ro_slab = mk_buf("deck-ro-slab", slab_bytes, rw_usage);
        let ping_a = mk_buf("deck-ping-a", slab_bytes, rw_usage);
        let pong_b = mk_buf("deck-pong-b", slab_bytes, rw_usage);
        let atomic_slab = mk_buf("deck-atomic", 256 * 1024, rw_usage);
        let indirect_args = mk_buf(
            "deck-indirect-args",
            64 * 1024,
            wgpu::BufferUsages::STORAGE
                | wgpu::BufferUsages::INDIRECT
                | wgpu::BufferUsages::COPY_DST
                | wgpu::BufferUsages::COPY_SRC,
        );
        let frame_ubo = mk_buf(
            "deck-frame-ubo",
            FRAME_UBO_BYTES as u64,
            wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
        );
        let dispatch_ubo = mk_buf(
            "deck-dispatch-ubo",
            256 * u64::from(DISPATCH_UBO_STRIDE),
            wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
        );

        let sdf_atlas_3d = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-sdf-atlas-3d"),
            size: wgpu::Extent3d { width: 32, height: 32, depth_or_array_layers: 32 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D3,
            format: wgpu::TextureFormat::R16Float,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        let mat_atlas_3d = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-mat-atlas-3d"),
            size: wgpu::Extent3d { width: 32, height: 32, depth_or_array_layers: 32 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D3,
            format: wgpu::TextureFormat::Rgba16Float,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        let bilinear_2d_array = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-bilinear-2d-array"),
            size: wgpu::Extent3d { width: 64, height: 64, depth_or_array_layers: 4 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba16Float,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        let vis_color0 = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-vis-c0"),
            size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rg32Uint,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        });
        let vis_color1 = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-vis-c1"),
            size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rg32Uint,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        });
        let vis_depth = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-vis-depth"),
            size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Depth32Float,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
            view_formats: &[],
        });
        let present_tex = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("deck-present"),
            size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        });
        let smp_linear = device.create_sampler(&wgpu::SamplerDescriptor {
            label: Some("deck-smp-linear"),
            mag_filter: wgpu::FilterMode::Linear,
            min_filter: wgpu::FilterMode::Linear,
            mipmap_filter: wgpu::MipmapFilterMode::Linear,
            ..Default::default()
        });

        let all_vis = wgpu::ShaderStages::COMPUTE
            | wgpu::ShaderStages::VERTEX
            | wgpu::ShaderStages::FRAGMENT;
        let bgl0 = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("deck-bgl0"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: true },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 1,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Texture {
                        sample_type: wgpu::TextureSampleType::Float { filterable: true },
                        view_dimension: wgpu::TextureViewDimension::D3,
                        multisampled: false,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 2,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Texture {
                        sample_type: wgpu::TextureSampleType::Float { filterable: true },
                        view_dimension: wgpu::TextureViewDimension::D3,
                        multisampled: false,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 3,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Texture {
                        sample_type: wgpu::TextureSampleType::Float { filterable: true },
                        view_dimension: wgpu::TextureViewDimension::D2Array,
                        multisampled: false,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 4,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Sampler(wgpu::SamplerBindingType::Filtering),
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 5,
                    visibility: all_vis,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
            ],
        });

        let bgl1_compute = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("deck-bgl1-compute"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: true },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 1,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: false },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 2,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: false },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 3,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: true,
                        min_binding_size: std::num::NonZeroU64::new(64),
                    },
                    count: None,
                },
            ],
        });

        let bgl1_render = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("deck-bgl1-render"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: true },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 3,
                    visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: true,
                        min_binding_size: std::num::NonZeroU64::new(64),
                    },
                    count: None,
                },
            ],
        });

        let sdf_v = sdf_atlas_3d.create_view(&Default::default());
        let mat_v = mat_atlas_3d.create_view(&Default::default());
        let arr_v = bilinear_2d_array.create_view(&wgpu::TextureViewDescriptor {
            dimension: Some(wgpu::TextureViewDimension::D2Array),
            ..Default::default()
        });

        let bg0 = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("deck-bg0"),
            layout: &bgl0,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: ro_slab.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: wgpu::BindingResource::TextureView(&sdf_v) },
                wgpu::BindGroupEntry { binding: 2, resource: wgpu::BindingResource::TextureView(&mat_v) },
                wgpu::BindGroupEntry { binding: 3, resource: wgpu::BindingResource::TextureView(&arr_v) },
                wgpu::BindGroupEntry { binding: 4, resource: wgpu::BindingResource::Sampler(&smp_linear) },
                wgpu::BindGroupEntry { binding: 5, resource: frame_ubo.as_entire_binding() },
            ],
        });

        let mk_bg1 = |label, pin: &wgpu::Buffer, pout: &wgpu::Buffer, b2: &wgpu::Buffer| {
            device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some(label),
                layout: &bgl1_compute,
                entries: &[
                    wgpu::BindGroupEntry { binding: 0, resource: pin.as_entire_binding() },
                    wgpu::BindGroupEntry { binding: 1, resource: pout.as_entire_binding() },
                    wgpu::BindGroupEntry { binding: 2, resource: b2.as_entire_binding() },
                    wgpu::BindGroupEntry {
                        binding: 3,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: &dispatch_ubo,
                            offset: 0,
                            size: std::num::NonZeroU64::new(u64::from(DISPATCH_UBO_STRIDE)),
                        }),
                    },
                ],
            })
        };
        let bg1_ab = mk_bg1("deck-bg1-ab", &ping_a, &pong_b, &atomic_slab);
        let bg1_ba = mk_bg1("deck-bg1-ba", &pong_b, &ping_a, &atomic_slab);
        let bg1_admin_ab = mk_bg1("deck-bg1-admin-ab", &ping_a, &pong_b, &indirect_args);
        let bg1_admin_ba = mk_bg1("deck-bg1-admin-ba", &pong_b, &ping_a, &indirect_args);

        let mk_bg1_render = |label, buf: &wgpu::Buffer| {
            device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some(label),
                layout: &bgl1_render,
                entries: &[
                    wgpu::BindGroupEntry { binding: 0, resource: buf.as_entire_binding() },
                    wgpu::BindGroupEntry {
                        binding: 3,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: &dispatch_ubo,
                            offset: 0,
                            size: std::num::NonZeroU64::new(u64::from(DISPATCH_UBO_STRIDE)),
                        }),
                    },
                ],
            })
        };
        let bg1_vis_a = mk_bg1_render("deck-bg1-vis-a", &ping_a);
        let bg1_vis_b = mk_bg1_render("deck-bg1-vis-b", &pong_b);

        let compute_pl = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("deck-compute-pl"),
            bind_group_layouts: &[Some(&bgl0), Some(&bgl1_compute)],
            immediate_size: 0,
        });
        let render_pl = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("deck-render-pl"),
            bind_group_layouts: &[Some(&bgl0), Some(&bgl1_render)],
            immediate_size: 0,
        });

        let mk_compute = |label: &str, src: &str, entry: &str| {
            let sm = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some(label),
                source: wgpu::ShaderSource::Wgsl(src.into()),
            });
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some(label),
                layout: Some(&compute_pl),
                module: &sm,
                entry_point: Some(entry),
                compilation_options: Default::default(),
                cache: None,
            })
        };

        let vm_pipelines = [
            mk_compute("deck_micro12", DECK_MICRO12_WGSL, "main"),
            mk_compute("deck_fast32", DECK_FAST32_WGSL, "main"),
            mk_compute("deck_tile", DECK_TILE_WGSL, "main"),
            mk_compute("deck_wide", DECK_WIDE_WGSL, "main"),
            mk_compute("deck_admin", DECK_ADMIN_WGSL, "main"),
        ];

        let trace_sm = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("deck_trace"),
            source: wgpu::ShaderSource::Wgsl(DECK_TRACE_WGSL.into()),
        });
        let mk_trace = |label, entry| {
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some(label),
                layout: Some(&compute_pl),
                module: &trace_sm,
                entry_point: Some(entry),
                compilation_options: Default::default(),
                cache: None,
            })
        };
        let trace_pipelines = [
            mk_trace("deck_trace_march", "trace_march"),
            mk_trace("deck_trace_shadow", "trace_shadow"),
            mk_trace("deck_trace_mpm", "trace_mpm"),
        ];

        let vis_sm = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("deck_visbuf"),
            source: wgpu::ShaderSource::Wgsl(DECK_VISBUF_WGSL.into()),
        });
        let vis_targets = [
            Some(wgpu::ColorTargetState {
                format: wgpu::TextureFormat::Rg32Uint,
                blend: None,
                write_mask: wgpu::ColorWrites::ALL,
            }),
            Some(wgpu::ColorTargetState {
                format: wgpu::TextureFormat::Rg32Uint,
                blend: None,
                write_mask: wgpu::ColorWrites::ALL,
            }),
        ];
        let mk_vis = |label, vs, fs| {
            device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                label: Some(label),
                layout: Some(&render_pl),
                vertex: wgpu::VertexState {
                    module: &vis_sm,
                    entry_point: Some(vs),
                    compilation_options: Default::default(),
                    buffers: &[],
                },
                fragment: Some(wgpu::FragmentState {
                    module: &vis_sm,
                    entry_point: Some(fs),
                    compilation_options: Default::default(),
                    targets: &vis_targets,
                }),
                primitive: wgpu::PrimitiveState::default(),
                depth_stencil: Some(wgpu::DepthStencilState {
                    format: wgpu::TextureFormat::Depth32Float,
                    depth_write_enabled: Some(true),
                    depth_compare: Some(wgpu::CompareFunction::Less),
                    stencil: wgpu::StencilState::default(),
                    bias: wgpu::DepthBiasState::default(),
                }),
                multisample: wgpu::MultisampleState::default(),
                multiview_mask: None,
                cache: None,
            })
        };
        let vis_pipelines = [
            mk_vis("vis_box", "vis_box_vs", "vis_box_fs"),
            mk_vis("vis_plane", "vis_plane_vs", "vis_plane_fs"),
            mk_vis("vis_grain", "vis_grain_vs", "vis_grain_fs"),
        ];

        let pres_sm = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("deck_present"),
            source: wgpu::ShaderSource::Wgsl(DECK_PRESENT_WGSL.into()),
        });
        let present_pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
            label: Some("deck_present"),
            layout: Some(&render_pl),
            vertex: wgpu::VertexState {
                module: &pres_sm,
                entry_point: Some("present_vs"),
                compilation_options: Default::default(),
                buffers: &[],
            },
            fragment: Some(wgpu::FragmentState {
                module: &pres_sm,
                entry_point: Some("present_fs"),
                compilation_options: Default::default(),
                targets: &[Some(wgpu::ColorTargetState {
                    format: wgpu::TextureFormat::Rgba8Unorm,
                    blend: None,
                    write_mask: wgpu::ColorWrites::ALL,
                })],
            }),
            primitive: wgpu::PrimitiveState::default(),
            depth_stencil: None,
            multisample: wgpu::MultisampleState::default(),
            multiview_mask: None,
            cache: None,
        });

        Ok(Self {
            device,
            queue,
            ro_slab,
            ping_a,
            pong_b,
            atomic_slab,
            indirect_args,
            frame_ubo,
            dispatch_ubo,
            sdf_atlas_3d,
            mat_atlas_3d,
            bilinear_2d_array,
            vis_color0,
            vis_color1,
            vis_depth,
            present_tex,
            bg0,
            bg1_ab,
            bg1_ba,
            bg1_admin_ab,
            bg1_admin_ba,
            bg1_vis_a,
            bg1_vis_b,
            vm_pipelines,
            trace_pipelines,
            vis_pipelines,
            present_pipeline,
            width: w,
            height: h,
        })
    }

    /// Uploads raw bytes into one of the Core WebGPU slabs (`slab::RO_WORLD`, `PING_A`, `PONG_B`).
    pub fn upload_slab(&self, slab_id: u32, byte_off: u64, data: &[u8]) {
        let buf = match slab_id {
            slab::RO_WORLD => &self.ro_slab,
            slab::PING_A => &self.ping_a,
            slab::PONG_B => &self.pong_b,
            slab::ATOMIC_MISC => &self.atomic_slab,
            slab::INDIRECT_ARGS => &self.indirect_args,
            _ => return,
        };
        self.queue.write_buffer(buf, byte_off, data);
    }

    /// Uploads dynamic `DispatchUbo` array into `@group(1) @binding(3)` at `256 B` stride.
    /// Rejects `ubos.len() > 252` so slots `252..256` remain reserved for `PRESENT` UBOs.
    pub fn upload_dispatch_ubos(&self, ubos: &[DispatchUbo]) -> crate::Result<()> {
        if ubos.len() > 252 {
            return Err(crate::Error(format!(
                "deck_ring: {} DispatchUbos exceeds 252-slot cap (slots 252..256 reserved for PRESENT)",
                ubos.len()
            )));
        }
        let mut staging = vec![0u8; ubos.len() * (DISPATCH_UBO_STRIDE as usize)];
        for (i, u) in ubos.iter().enumerate() {
            let base = i * (DISPATCH_UBO_STRIDE as usize);
            for (j, &w) in u.to_words().iter().enumerate() {
                staging[base + j * 4..base + j * 4 + 4].copy_from_slice(&w.to_le_bytes());
            }
        }
        if !staging.is_empty() {
            self.queue.write_buffer(&self.dispatch_ubo, 0, &staging);
        }
        Ok(())
    }

    /// Uploads `FrameUbo` (`256 B`) to `@group(0) @binding(5)`.
    pub fn upload_frame_ubo(&self, bytes: &[u8]) {
        let mut buf = [0u8; FRAME_UBO_BYTES];
        let n = bytes.len().min(FRAME_UBO_BYTES);
        buf[..n].copy_from_slice(&bytes[..n]);
        self.queue.write_buffer(&self.frame_ubo, 0, &buf);
    }

    fn slab_buffer(&self, slab_id: u32) -> Option<&wgpu::Buffer> {
        match slab_id {
            slab::RO_WORLD => Some(&self.ro_slab),
            slab::PING_A => Some(&self.ping_a),
            slab::PONG_B => Some(&self.pong_b),
            slab::ATOMIC_MISC => Some(&self.atomic_slab),
            slab::INDIRECT_ARGS => Some(&self.indirect_args),
            _ => None,
        }
    }

    /// Executes a batch of fixed `DECK` GPU Command Ring records on `wgpu`.
    pub fn execute_ring(&self, cmds: &[RingCmd], ubos: &[DispatchUbo]) -> crate::Result<()> {
        self.upload_dispatch_ubos(ubos)?;
        let mut enc = self.device.create_command_encoder(&wgpu::CommandEncoderDescriptor {
            label: Some("deck-ring-enc"),
        });
        let mut present_idx = 0u32;

        for c in cmds {
            match c.op {
                cmd::NOP => {}
                cmd::DISPATCH_VM => {
                    let t = (c.args[0] as usize).min(4);
                    let ubo_off = c.args[1].min(251) * DISPATCH_UBO_STRIDE;
                    let (gx, gy, gz) = (c.args[2], c.args[3], c.args[4]);
                    let parity = c.args[5] & 1;
                    let bg1 = if t == tier::ADMIN as usize {
                        if parity == 0 { &self.bg1_admin_ab } else { &self.bg1_admin_ba }
                    } else if parity == 0 {
                        &self.bg1_ab
                    } else {
                        &self.bg1_ba
                    };
                    let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                    pass.set_pipeline(&self.vm_pipelines[t]);
                    pass.set_bind_group(0, &self.bg0, &[]);
                    pass.set_bind_group(1, bg1, &[ubo_off]);
                    pass.dispatch_workgroups(gx, gy, gz);
                }
                cmd::DISPATCH_VM_INDIRECT => {
                    let t = (c.args[0] as usize).min(3);
                    let ubo_off = c.args[1].min(251) * DISPATCH_UBO_STRIDE;
                    let ind_off = u64::from(c.args[2]);
                    let parity = c.args[3] & 1;
                    let bg1 = if parity == 0 { &self.bg1_ab } else { &self.bg1_ba };
                    let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                    pass.set_pipeline(&self.vm_pipelines[t]);
                    pass.set_bind_group(0, &self.bg0, &[]);
                    pass.set_bind_group(1, bg1, &[ubo_off]);
                    pass.dispatch_workgroups_indirect(&self.indirect_args, ind_off);
                }
                cmd::DISPATCH_TRACE => {
                    let entry = (c.args[0] as usize).min(2);
                    let ubo_off = c.args[1].min(251) * DISPATCH_UBO_STRIDE;
                    let (gx, gy, gz) = (c.args[2], c.args[3], c.args[4]);
                    let parity = c.args[5] & 1;
                    let bg1 = if parity == 0 { &self.bg1_ab } else { &self.bg1_ba };
                    let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                    pass.set_pipeline(&self.trace_pipelines[entry]);
                    pass.set_bind_group(0, &self.bg0, &[]);
                    pass.set_bind_group(1, bg1, &[ubo_off]);
                    pass.dispatch_workgroups(gx, gy, gz);
                }
                cmd::DRAW_VISBUF => {
                    let pipe = (c.args[0] as usize).min(vis_pipe::VIS_GRAIN as usize);
                    let verts = c.args[1];
                    let insts = c.args[2];
                    let first_v = c.args[3];
                    let clear = (c.args[4] & 1) != 0;
                    let parity = (c.args[4] >> 1) & 1;
                    let ubo_off = c.args[5].min(251) * DISPATCH_UBO_STRIDE;
                    let v0 = self.vis_color0.create_view(&Default::default());
                    let v1 = self.vis_color1.create_view(&Default::default());
                    let vd = self.vis_depth.create_view(&Default::default());
                    let load_c = if clear {
                        wgpu::LoadOp::Clear(wgpu::Color::TRANSPARENT)
                    } else {
                        wgpu::LoadOp::Load
                    };
                    let load_d = if clear { wgpu::LoadOp::Clear(1.0) } else { wgpu::LoadOp::Load };
                    let mut rpass = enc.begin_render_pass(&wgpu::RenderPassDescriptor {
                        label: Some("deck-visbuf"),
                        color_attachments: &[
                            Some(wgpu::RenderPassColorAttachment {
                                view: &v0,
                                depth_slice: None,
                                resolve_target: None,
                                ops: wgpu::Operations { load: load_c, store: wgpu::StoreOp::Store },
                            }),
                            Some(wgpu::RenderPassColorAttachment {
                                view: &v1,
                                depth_slice: None,
                                resolve_target: None,
                                ops: wgpu::Operations { load: load_c, store: wgpu::StoreOp::Store },
                            }),
                        ],
                        depth_stencil_attachment: Some(wgpu::RenderPassDepthStencilAttachment {
                            view: &vd,
                            depth_ops: Some(wgpu::Operations { load: load_d, store: wgpu::StoreOp::Store }),
                            stencil_ops: None,
                        }),
                        ..Default::default()
                    });
                    rpass.set_pipeline(&self.vis_pipelines[pipe]);
                    rpass.set_bind_group(0, &self.bg0, &[]);
                    let bg1 = if parity == 0 { &self.bg1_vis_a } else { &self.bg1_vis_b };
                    rpass.set_bind_group(1, bg1, &[ubo_off]);
                    rpass.draw(first_v..first_v + verts, 0..insts);
                }
                cmd::PRESENT => {
                    let pv = self.present_tex.create_view(&Default::default());
                    // Stage PresentUbo into reserved slots 252..256 so multiple PRESENTs don't clobber.
                    let slot = 252u32 + (present_idx & 3);
                    present_idx = present_idx.wrapping_add(1);
                    let pres_slot = slot * DISPATCH_UBO_STRIDE;
                    let mut pres_bytes = [0u8; 16];
                    pres_bytes[0..4].copy_from_slice(&c.args[0].max(1).to_le_bytes());
                    pres_bytes[4..8].copy_from_slice(&c.args[1].max(1).to_le_bytes());
                    pres_bytes[8..12].copy_from_slice(&c.args[2].to_le_bytes());
                    pres_bytes[12..16].copy_from_slice(&c.args[3].to_le_bytes());
                    self.queue.write_buffer(&self.dispatch_ubo, u64::from(pres_slot), &pres_bytes);
                    let parity = c.args[4] & 1;
                    let bg1 = if parity == 0 { &self.bg1_vis_b } else { &self.bg1_vis_a };
                    let mut rpass = enc.begin_render_pass(&wgpu::RenderPassDescriptor {
                        label: Some("deck-present"),
                        color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                            view: &pv,
                            depth_slice: None,
                            resolve_target: None,
                            ops: wgpu::Operations {
                                load: wgpu::LoadOp::Clear(wgpu::Color::BLACK),
                                store: wgpu::StoreOp::Store,
                            },
                        })],
                        depth_stencil_attachment: None,
                        ..Default::default()
                    });
                    rpass.set_pipeline(&self.present_pipeline);
                    rpass.set_bind_group(0, &self.bg0, &[]);
                    rpass.set_bind_group(1, bg1, &[pres_slot]);
                    rpass.draw(0..3, 0..1);
                }
                cmd::COPY_SLAB => {
                    let Some(src) = self.slab_buffer(c.args[0]) else { continue };
                    let Some(dst) = self.slab_buffer(c.args[2]) else { continue };
                    let src_off = u64::from(c.args[1]) & !3;
                    let dst_off = u64::from(c.args[3]) & !3;
                    let len = u64::from(c.args[4]) & !3;
                    if len > 0
                        && src_off.checked_add(len).is_some_and(|e| e <= src.size())
                        && dst_off.checked_add(len).is_some_and(|e| e <= dst.size())
                    {
                        enc.copy_buffer_to_buffer(src, src_off, dst, dst_off, len);
                    }
                }
                cmd::COPY_BUF_TO_TEX3D => {
                    let tex = if c.args[0] == 0 { &self.sdf_atlas_3d } else { &self.mat_atlas_3d };
                    let bpr = c.args[2].max(256);
                    let rpi = c.args[3].max(1);
                    let ox = c.args[4];
                    let oy = c.args[5] & 0xFFFF;
                    let oz = (c.args[5] >> 16) & 0xFFFF;
                    let ew = (c.args[6] & 0x3FF).max(1);
                    let eh = ((c.args[6] >> 10) & 0x3FF).max(1);
                    let ed = ((c.args[6] >> 20) & 0x3FF).max(1);
                    enc.copy_buffer_to_texture(
                        wgpu::TexelCopyBufferInfo {
                            buffer: &self.pong_b,
                            layout: wgpu::TexelCopyBufferLayout {
                                offset: u64::from(c.args[1]),
                                bytes_per_row: Some(bpr),
                                rows_per_image: Some(rpi),
                            },
                        },
                        wgpu::TexelCopyTextureInfo {
                            texture: tex,
                            mip_level: 0,
                            origin: wgpu::Origin3d { x: ox, y: oy, z: oz },
                            aspect: wgpu::TextureAspect::All,
                        },
                        wgpu::Extent3d { width: ew, height: eh, depth_or_array_layers: ed },
                    );
                }
                cmd::COPY_BUF_TO_TEX2D_ARR => {
                    let layer = c.args[0];
                    let bpr = c.args[2].max(256);
                    enc.copy_buffer_to_texture(
                        wgpu::TexelCopyBufferInfo {
                            buffer: &self.pong_b,
                            layout: wgpu::TexelCopyBufferLayout {
                                offset: u64::from(c.args[1]),
                                bytes_per_row: Some(bpr),
                                rows_per_image: None,
                            },
                        },
                        wgpu::TexelCopyTextureInfo {
                            texture: &self.bilinear_2d_array,
                            mip_level: 0,
                            origin: wgpu::Origin3d { x: c.args[3], y: c.args[4], z: layer },
                            aspect: wgpu::TextureAspect::All,
                        },
                        wgpu::Extent3d { width: c.args[5].max(1), height: c.args[6].max(1), depth_or_array_layers: 1 },
                    );
                }
                cmd::CLEAR_SLAB => {
                    let Some(buf) = self.slab_buffer(c.args[0]) else { continue };
                    let off = u64::from(c.args[1]) & !3;
                    let len = u64::from(c.args[2]) & !3;
                    if len > 0 && off.checked_add(len).is_some_and(|e| e <= buf.size()) {
                        enc.clear_buffer(buf, off, Some(len));
                    }
                }
                _ => {}
            }
        }

        self.queue.submit(Some(enc.finish()));
        let _ = self.device.poll(wgpu::PollType::wait_indefinitely());
        Ok(())
    }

    /// Reads back `byte_len` bytes from `slab_id` at `byte_off` synchronously.
    pub fn readback_slab(&self, slab_id: u32, byte_off: u64, byte_len: usize) -> crate::Result<Vec<u8>> {
        let src = match slab_id {
            slab::RO_WORLD => &self.ro_slab,
            slab::PING_A => &self.ping_a,
            slab::PONG_B => &self.pong_b,
            slab::ATOMIC_MISC => &self.atomic_slab,
            slab::INDIRECT_ARGS => &self.indirect_args,
            _ => return Err(crate::Error("deck_ring: invalid readback slab".into())),
        };
        let aligned = ((byte_len as u64).max(4) + 3) & !3;
        let rb = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("deck-rb"),
            size: aligned,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut enc = self.device.create_command_encoder(&Default::default());
        enc.copy_buffer_to_buffer(src, byte_off, &rb, 0, aligned);
        self.queue.submit(Some(enc.finish()));
        let slice = rb.slice(..);
        let (tx, rx) = mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        let _ = self.device.poll(wgpu::PollType::wait_indefinitely());
        rx.recv()
            .map_err(|e| crate::Error(format!("deck_ring map recv: {e}")))?
            .map_err(|e| crate::Error(format!("deck_ring map err: {e}")))?;
        let mapped = slice
            .get_mapped_range()
            .map_err(|e| crate::Error(format!("deck_ring mapped range: {e}")))?;
        let data = mapped[..byte_len].to_vec();
        drop(mapped);
        rb.unmap();
        Ok(data)
    }

    /// Reads back the offscreen `present_tex` (`RGBA8Unorm`, `width x height`) as tightly packed RGBA8 bytes.
    pub fn readback_present_rgba8(&self) -> crate::Result<Vec<u8>> {
        let bpr = (self.width * 4).div_ceil(256) * 256;
        let rb = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("deck-present-rb"),
            size: u64::from(bpr) * u64::from(self.height),
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut enc = self.device.create_command_encoder(&Default::default());
        enc.copy_texture_to_buffer(
            wgpu::TexelCopyTextureInfo {
                texture: &self.present_tex,
                mip_level: 0,
                origin: wgpu::Origin3d::ZERO,
                aspect: wgpu::TextureAspect::All,
            },
            wgpu::TexelCopyBufferInfo {
                buffer: &rb,
                layout: wgpu::TexelCopyBufferLayout {
                    offset: 0,
                    bytes_per_row: Some(bpr),
                    rows_per_image: Some(self.height),
                },
            },
            wgpu::Extent3d { width: self.width, height: self.height, depth_or_array_layers: 1 },
        );
        self.queue.submit(Some(enc.finish()));
        let slice = rb.slice(..);
        let (tx, rx) = mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        let _ = self.device.poll(wgpu::PollType::wait_indefinitely());
        rx.recv()
            .map_err(|e| crate::Error(format!("deck_ring present map recv: {e}")))?
            .map_err(|e| crate::Error(format!("deck_ring present map err: {e}")))?;
        let mapped = slice
            .get_mapped_range()
            .map_err(|e| crate::Error(format!("deck_ring present mapped range: {e}")))?;
        let mut out = vec![0u8; (self.width * self.height * 4) as usize];
        for y in 0..self.height as usize {
            let src_off = y * (bpr as usize);
            let dst_off = y * (self.width as usize) * 4;
            let row_len = (self.width as usize) * 4;
            out[dst_off..dst_off + row_len].copy_from_slice(&mapped[src_off..src_off + row_len]);
        }
        drop(mapped);
        rb.unmap();
        Ok(out)
    }

    pub fn size(&self) -> (u32, u32) {
        (self.width, self.height)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wrela_isa::encode::{encode_f12_v5, pack_i, pack_r};
    use wrela_isa::eval_v5::{V5Env, eval_v5_u32};
    use wrela_isa::spec::v5;

    #[test]
    fn deck_gpu_ring_compiles_all_8_core_webgpu_modules_and_matches_flux_oracle() {
        let Ok(exec) = DeckGpuExecutor::new(64, 64) else {
            return; // skip only if headless environment has zero GPU adapter
        };
        // Sphere SDF `length(p - (0.5, -0.25, 0)) - 0.5` executed on `deck_micro12.wgsl`!
        let c_half = encode_f12_v5(0.5).unwrap();
        let c_neg_q = encode_f12_v5(-0.25).unwrap();
        let c_neg_half = encode_f12_v5(-0.5).unwrap();
        let prog = [
            pack_i(v5::X, 0, 0, c_half, false),
            pack_i(v5::Y, 1, 0, c_neg_q, false),
            pack_i(v5::Z, 2, 0, 0, false),
            pack_r(v5::LEN3, 3, 0, 0, 0),
            pack_i(v5::ADD_C, 4, 3, c_neg_half, false),
            v5::SEG_END,
            0,
            0,
        ];
        let mut ro_bytes = Vec::new();
        for &w in &prog {
            ro_bytes.extend_from_slice(&w.to_le_bytes());
        }
        exec.upload_slab(slab::RO_WORLD, 0, &ro_bytes);

        let pts: [[f32; 4]; 4] = [
            [0.5, -0.25, 0.0, 0.0],
            [1.5, -0.25, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0],
            [-1.0, 2.0, 0.5, 0.0],
        ];
        let mut in_bytes = Vec::new();
        for p in &pts {
            for &c in p {
                in_bytes.extend_from_slice(&c.to_le_bytes());
            }
        }
        exec.upload_slab(slab::PING_A, 0, &in_bytes);

        let ubo = DispatchUbo {
            entry_pc: 0,
            op_count: 6,
            const_off: 16,
            out_reg_flags: 4,
            cap0_base: 0,
            cap0_mask: 0xFFFF,
            cap1_base: 0,
            cap1_mask: 0xFFFF,
            work_w: 4,
            work_h: 1,
            work_d: 1,
            ..Default::default()
        };
        exec.execute_ring(
            &[RingCmd::new(cmd::DISPATCH_VM, [tier::MICRO12, 0, 1, 1, 1, 0, 1])],
            &[ubo],
        )
        .expect("execute deck_micro12 on wgpu");

        let rb = exec.readback_slab(slab::PONG_B, 0, 16).expect("readback");
        for (i, p) in pts.iter().enumerate() {
            let gpu_val = f32::from_le_bytes([rb[i * 4], rb[i * 4 + 1], rb[i * 4 + 2], rb[i * 4 + 3]]);
            let mut env = V5Env::default();
            env.p = [p[0], p[1], p[2]];
            let ref_val = f32::from_bits(eval_v5_u32(&prog[..6], &[], &env, 4));
            assert!(
                (gpu_val - ref_val).abs() <= 1e-5,
                "pt {i}: wgpu deck_micro12={gpu_val} vs ref={ref_val}"
            );
        }

        // Also test COPY_SLAB + deck_fast32 + deck_wide across randomized FLUX streams!
        let mut seed: u64 = 0x5EED_CAFE_1234_5678;
        let mut next_u32 = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 32) as u32
        };
        for case in 0..16usize {
            let op_sel = match case % 4 {
                0 => v5::ADD,
                1 => v5::SUB,
                2 => v5::MIN,
                _ => v5::MAX,
            };
            let c0 = encode_f12_v5(((next_u32() % 5) as f32 - 2.0) * 0.25).unwrap_or(0);
            let stream = [
                pack_i(v5::X, 0, 0, c0, false),
                pack_i(v5::Y, 1, 0, 0, false),
                pack_i(v5::Z, 2, 0, 0, false),
                pack_r(v5::LEN3, 3, 0, 0, 0),
                pack_r(op_sel, 4, 3, 1, 2),
                v5::SEG_END,
                0,
                0,
            ];
            let mut ro = Vec::new();
            for &w in &stream { ro.extend_from_slice(&w.to_le_bytes()); }
            exec.upload_slab(slab::RO_WORLD, 0, &ro);
            let tier_sel = match case % 3 {
                0 => tier::MICRO12,
                1 => tier::FAST32,
                _ => tier::WIDE,
            };
            exec.execute_ring(
                &[
                    RingCmd::new(cmd::DISPATCH_VM, [tier_sel, 0, 1, 1, 1, 0, 0]),
                    RingCmd::new(cmd::COPY_SLAB, [slab::PONG_B, 0, slab::ATOMIC_MISC, 0, 16, 0, 0]),
                ],
                &[ubo],
            )
            .expect("execute randomized tier + copy_slab");
            let rb2 = exec.readback_slab(slab::ATOMIC_MISC, 0, 16).expect("readback copied slab");
            for (i, p) in pts.iter().enumerate() {
                let gv = f32::from_le_bytes([rb2[i * 4], rb2[i * 4 + 1], rb2[i * 4 + 2], rb2[i * 4 + 3]]);
                let mut env = V5Env::default();
                env.p = [p[0], p[1], p[2]];
                let rv = f32::from_bits(eval_v5_u32(&stream[..6], &[], &env, 4));
                assert!(
                    (gv - rv).abs() <= 1e-5,
                    "case {case} tier {tier_sel} pt {i}: gpu={gv} vs ref={rv}"
                );
            }
        }
    }
}
