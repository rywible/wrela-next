//! Portable `Transient` attachment lifetime (`MTLStorageMode::Memoryless` on Metal,
//! `VK_IMAGE_USAGE_TRANSIENT_ATTACHMENT_BIT` with `LAZILY_ALLOCATED` -> `DEVICE_LOCAL` fallback
//! on Vulkan) and `StoreOp::DontCare` render-pass lowering tests.

use wrela_abi::stream::TextureFormat;
use wrela_gpu::{
    ColorAttachment, DepthAttachment, Device, DeviceOptions, LoadOp, RenderPassDesc, StoreOp,
    TextureDesc, TextureDimension, TextureUsage, ViewDesc, ViewDimension,
};

#[test]
fn transient_depth_and_dont_care_store_render_cleanly() {
    let device = match Device::open(&DeviceOptions {
        label: "transient_test".to_string(),
        allow_software: true,
        features: None,
        core_only: false,
    }) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("skipping GPU test (no adapter): {e}");
            return;
        }
    };
    let color = device.create_texture(&TextureDesc {
        label: "color",
        width: 32,
        height: 32,
        depth_or_layers: 1,
        levels: 1,
        dimension: TextureDimension::D2,
        format: TextureFormat::Rgba8,
        usage: TextureUsage {
            sampled: true,
            storage: false,
            render: true,
            copy_src: true,
            copy_dst: true,
            transient: false,
        },
    });
    let transient_depth = device.create_texture(&TextureDesc {
        label: "transient_depth",
        width: 32,
        height: 32,
        depth_or_layers: 1,
        levels: 1,
        dimension: TextureDimension::D2,
        format: TextureFormat::Depth32Float,
        usage: TextureUsage {
            sampled: false,
            storage: false,
            render: true,
            copy_src: false,
            copy_dst: false,
            transient: true,
        },
    });
    let transient_color = device.create_texture(&TextureDesc {
        label: "transient_color",
        width: 32,
        height: 32,
        depth_or_layers: 1,
        levels: 1,
        dimension: TextureDimension::D2,
        format: TextureFormat::Rgba8,
        usage: TextureUsage {
            sampled: false,
            storage: false,
            render: true,
            copy_src: false,
            copy_dst: false,
            transient: true,
        },
    });
    let view_2d = ViewDesc {
        dimension: ViewDimension::D2,
        base_level: 0,
        level_count: Some(1),
        base_layer: 0,
        layer_count: Some(1),
    };
    let color_view = color.create_view(&view_2d);
    let depth_view = transient_depth.create_view(&view_2d);
    let tc_view = transient_color.create_view(&view_2d);

    let mut enc = device.create_command_encoder("transient_pass");
    {
        let colors = [
            ColorAttachment {
                view: &color_view,
                load: LoadOp::Clear([0.25, 0.5, 0.75, 1.0]),
                store: StoreOp::Store,
            },
            ColorAttachment {
                view: &tc_view,
                load: LoadOp::Clear([0.0, 0.0, 0.0, 1.0]),
                store: StoreOp::DontCare,
            },
        ];
        let depth = Some(DepthAttachment {
            view: &depth_view,
            load: LoadOp::Clear(0.0),
            store: StoreOp::DontCare,
        });
        let _rp = enc.begin_render_pass(&RenderPassDesc {
            label: "transient_clear",
            colors: &colors,
            depth,
            timestamps: None,
        });
    }
    let cb = enc.finish();
    let _ = device.submit(vec![cb]);
    device.wait_idle();
}
