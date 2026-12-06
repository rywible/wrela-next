//! Device buffers, textures, samplers, bind-group cache, staging rings, transfers, and VRAM stats.

use super::*;

/// `x` rounded up to a multiple of `alignment`.
pub(super) fn align_to(x: u64, alignment: u64) -> u64 {
    x.div_ceil(alignment) * alignment
}
/// The uniform ring's starting size.
pub(super) const RING_START: u64 = 64 * 1024;
/// Bounded upload staging ring ceiling (8 MiB): avoids long-lived staging bloat in browser VRAM.
pub(super) const UPLOAD_RING_CAP: u64 = 8 * 1024 * 1024;
/// A copy's extent in whole blocks of `format`: a rectangle of a compressed texture that reaches
/// its level's edge (the checker allows no other part block) covers that edge's last block, which
/// WebGPU counts in the level's physical size (a 4 × 4 BC level 1 is one 4 × 4 block).
pub(super) fn whole_blocks(format: TextureFormat, width: u32, height: u32) -> [u32; 3] {
    let b = format.block();
    [width.div_ceil(b) * b, height.div_ceil(b) * b, 1]
}

/// A live resource the program made.
pub(super) enum Resource {
    Buffer(wrela_gpu::Buffer),
    Texture(Texture),
    Sampler(wrela_gpu::Sampler),
}

/// A live texture, and the views of it that bindings and passes have asked for.
pub(super) struct Texture {
    pub(super) texture: wrela_gpu::Texture,
    pub(super) format: TextureFormat,
    /// Its views, by the view and its dimension: made once each.
    pub(super) views:
        std::cell::RefCell<HashMap<(View, wrela_gpu::ViewDimension, bool), wrela_gpu::TextureView>>,
}

impl Texture {
    /// A view of `view`'s levels and layers in `dimension` (`storage`: one level, the first if
    /// it names none, as a storage binding takes).
    fn view(
        &self,
        view: View,
        dimension: wrela_gpu::ViewDimension,
        storage: bool,
    ) -> wrela_gpu::TextureView {
        self.views
            .borrow_mut()
            .entry((view, dimension, storage))
            .or_insert_with(|| {
                let level = view.level.or(storage.then_some(0));
                self.texture.create_view(&wrela_gpu::ViewDesc {
                    dimension,
                    base_level: level.unwrap_or(0),
                    level_count: level.map(|_| 1),
                    base_layer: view.layer.unwrap_or(0),
                    layer_count: view.layer.map(|_| 1),
                })
            })
            .clone()
    }

    /// The 2D view of one level and layer: a pass's target.
    pub(super) fn target(&self, level: u32, layer: u32) -> wrela_gpu::TextureView {
        let dimension = wrela_gpu::ViewDimension::D2;
        self.view(View { level: Some(level), layer: Some(layer) }, dimension, false)
    }
}

/// A cached bind group: its pipeline, and the bindings it holds.
pub(super) type BindGroupKey = (u32, Arc<[Binding]>);

/// A buffer whose bytes for this submission are staged on the CPU and written to it at the
/// flush: the uniform ring, and the upload ring.
///
/// The upload ring holds this submission's buffer and texture writes: a copy of each from
/// there is recorded where the write is, so a write splits no work into submissions. Texture
/// rows are padded to 256 bytes, as buffer-to-texture copies require, and their uploads start
/// at that alignment too. (A queue write would have to come between two: the work recorded
/// before it must see the old
/// contents. Each submission waited for the GPU, which then started cold, and the pass after a
/// write measured a third more, the herd's culling 15 times.)
pub(super) struct Ring {
    pub(super) label: &'static str,
    pub(super) buffer: wrela_gpu::Buffer,
    pub(super) staging: Vec<u8>,
}

impl Ring {
    pub(super) fn new(device: &wrela_gpu::Device, label: &'static str, size: u64) -> Ring {
        let buffer = device.create_buffer(&wrela_gpu::BufferDesc { label, size, mappable: false });
        Ring { label, buffer, staging: Vec::new() }
    }

    fn capacity(&self) -> u64 {
        self.buffer.size()
    }

    /// Replaces the buffer, after a flush (nothing is staged), with one that holds `bytes`:
    /// twice its size at least, a power of two. Whether it did: not where that's over `most`.
    fn grow_to_fit(&mut self, device: &wrela_gpu::Device, bytes: u64, most: u64) -> bool {
        debug_assert!(self.staging.is_empty());
        let size = bytes.max(self.capacity() * 2).next_power_of_two();
        if size > most {
            return false;
        }
        let staging = std::mem::take(&mut self.staging);
        *self = Ring { staging, ..Ring::new(device, self.label, size) };
        true
    }

    /// Writes this submission's staged bytes to the buffer.
    pub(super) fn write(&mut self, device: &wrela_gpu::Device, counters: &mut Counters) {
        if !self.staging.is_empty() {
            device.write_buffer(&self.buffer, 0, &self.staging);
            counters.write_buffers += 1;
            counters.write_buffer_bytes += self.staging.len() as u64;
            self.staging.clear();
        }
    }

    /// Shrinks the ring buffer back to `cap` bytes after a flush if an oversized upload grew it.
    pub(super) fn shrink_if_over(&mut self, device: &wrela_gpu::Device, cap: u64) {
        if self.staging.is_empty() && self.capacity() > cap {
            self.staging.shrink_to(1024 * 1024);
            let staging = std::mem::take(&mut self.staging);
            *self = Ring { staging, ..Ring::new(device, self.label, cap) };
        }
    }
}

/// How a buffer, texture or sampler was made: what `Gpu::recover` makes again at its handle.
#[derive(Clone, Copy, Debug)]
pub(super) enum Made {
    Buffer {
        size: u32,
    },
    Texture {
        size: [u32; 3],
        format: TextureFormat,
        writable: bool,
        transient: bool,
        kind: TextureKind,
        levels: u32,
    },
    Sampler {
        linear: bool,
        repeat: bool,
        compare: Option<Compare>,
        mip_linear: bool,
        anisotropy: u32,
    },
}

/// How many destroyed handles the host remembers, to say when one a command names went.
pub(super) const GONE_KEPT: usize = 1 << 16;

/// Byte contribution and [`wrela_gpu::VramTag`] for a single tracked [`Made`] resource.
pub(super) fn made_vram(m: Made) -> Option<(wrela_gpu::VramTag, u64)> {
    use wrela_gpu::VramTag;
    match m {
        Made::Buffer { size } => {
            let b = u64::from(size).max(4).next_multiple_of(4);
            let tag = if b >= (1 << 20) { VramTag::Index } else { VramTag::Scratch };
            Some((tag, b))
        }
        Made::Texture { size: [w, h, d], format, transient, kind, levels, .. } => {
            if transient {
                return None;
            }
            let bpp = u64::from(format.bytes_per_texel().max(1));
            let lvls = levels.max(1);
            let layers = u64::from(d.max(1));
            let mut total = 0u64;
            for lvl in 0..lvls {
                let lw = u64::from((w.max(1) >> lvl).max(1));
                let lh = u64::from((h.max(1) >> lvl).max(1));
                let ld = if kind == TextureKind::D3 { (layers >> lvl).max(1) } else { layers };
                total = total.saturating_add(lw * lh * ld * bpp);
            }
            let tag = if kind == TextureKind::D3 {
                match format {
                    TextureFormat::R16Float => VramTag::Atlas,
                    TextureFormat::Rgba8 => VramTag::Substance,
                    TextureFormat::Rgba16Float
                        if (w == 32 || w == 128 || w == 256) && (h == 128 || h == 256) =>
                    {
                        VramTag::RadianceCache
                    }
                    TextureFormat::Rg32Uint
                    | TextureFormat::Rgba32Float
                    | TextureFormat::R32Float => VramTag::RadianceCache,
                    _ => VramTag::Substance,
                }
            } else {
                VramTag::Targets
            };
            Some((tag, total))
        }
        Made::Sampler { .. } => None,
    }
}

impl Gpu {
    pub(super) fn insert_made(&mut self, handle: u32, m: Made) {
        if let Some(old) = self.made.insert(handle, m)
            && let Some((tag, bytes)) = made_vram(old)
        {
            self.made_vram_by_tag[tag as usize] =
                self.made_vram_by_tag[tag as usize].saturating_sub(bytes);
        }
        if let Some((tag, bytes)) = made_vram(m) {
            self.made_vram_by_tag[tag as usize] =
                self.made_vram_by_tag[tag as usize].saturating_add(bytes);
        }
    }

    pub(super) fn remove_made(&mut self, handle: u32) -> Option<Made> {
        let removed = self.made.remove(&handle)?;
        if let Some((tag, bytes)) = made_vram(removed) {
            self.made_vram_by_tag[tag as usize] =
                self.made_vram_by_tag[tag as usize].saturating_sub(bytes);
        }
        Some(removed)
    }

    pub(super) fn clear_made(&mut self) {
        self.made.clear();
        self.made_vram_by_tag = [0; 6];
    }

    /// Live and peak GPU memory owned by this `Gpu` instance (isolated per scene/slot even when
    /// sharing one `SharedGpuPool` device), classified by [`wrela_gpu::VramTag`].
    pub(crate) fn vram_stats(&self) -> wrela_gpu::VramStats {
        use wrela_gpu::VramTag;
        let mut by_tag = self.made_vram_by_tag;
        let mut add = |tag: VramTag, bytes: u64| {
            by_tag[tag as usize] = by_tag[tag as usize].saturating_add(bytes);
        };
        add(VramTag::Scratch, self.ring.capacity());
        add(VramTag::Scratch, self.upload.capacity());
        if let Some(b) = &self.buffer_readback {
            add(VramTag::Scratch, b.size());
        }
        if let Some(b) = &self.image_readback {
            add(VramTag::Scratch, b.size());
        }
        if let Some(s) = &self.screen {
            let bpp = u64::from(s.format.bytes_per_texel().max(1));
            add(VramTag::Targets, u64::from(s.width) * u64::from(s.height) * bpp);
        }
        let live_bytes: u64 = by_tag.iter().copied().sum();
        static VRAM_LOG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *VRAM_LOG.get_or_init(|| std::env::var_os("WRELA_VRAM_LOG").is_some()) {
            let mut items: Vec<(u64, String)> = self
                .made
                .iter()
                .filter_map(|(id, m)| match *m {
                    Made::Buffer { size } if size >= (512 << 10) => {
                        Some((u64::from(size), format!("buf#{id} {:.2}MiB", f64::from(size) / 1048576.0)))
                    }
                    Made::Texture { size: [w, h, d], format, transient: false, kind, .. } => {
                        let b = u64::from(w) * u64::from(h) * u64::from(d.max(1)) * u64::from(format.bytes_per_texel().max(1));
                        if b >= (512 << 10) {
                            Some((b, format!("tex#{id} {:?} {w}x{h}x{d} {:?} {:.2}MiB", kind, format, b as f64 / 1048576.0)))
                        } else {
                            None
                        }
                    }
                    _ => None,
                })
                .collect();
            items.sort_by(|a, b| b.0.cmp(&a.0));
            eprintln!("vram_top (live={:.1}MiB): {}", live_bytes as f64 / 1048576.0, items.iter().take(15).map(|(_, s)| s.as_str()).collect::<Vec<_>>().join(", "));
        }
        wrela_gpu::VramStats {
            live_bytes,
            peak_bytes: self.vram_peak_bytes.max(live_bytes),
            by_tag,
        }
    }

    pub(super) fn record_vram_peak(&mut self) {
        let live = self.vram_stats().live_bytes;
        if live > self.vram_peak_bytes {
            self.vram_peak_bytes = live;
        }
    }

    /// Adaptive VRAM budget (MiB) given to the program.
    pub(crate) fn vram_budget_mib(&self) -> u32 {
        self.program_limits.vram_budget_mib
    }

    pub(super) fn buffer(&self, handle: u32) -> &wrela_gpu::Buffer {
        match &self.resources[&handle] {
            Resource::Buffer(b) => b,
            _ => unreachable!("the checker checked {handle} is a buffer"),
        }
    }

    /// The texture `handle`.
    pub(super) fn texture(&self, handle: u32) -> &Texture {
        match &self.resources[&handle] {
            Resource::Texture(t) => t,
            _ => unreachable!("the checker checked {handle} is a texture"),
        }
    }

    /// Bind group 0 of `pipeline` with these bindings, from the cache or made now.
    pub(super) fn bind_group(&mut self, pipeline: u32, bindings: &[Binding]) -> wrela_gpu::BindGroup {
        if let Some(bg) = self.bind_groups[pipeline as usize].get(bindings) {
            return bg.clone();
        }
        let p = &self.pipelines[pipeline as usize];
        // Each binding's resource, with a texture's view made first: an entry borrows its view.
        let resources: Vec<(&Resource, Option<wrela_gpu::TextureView>)> = bindings
            .iter()
            .zip(&p.bindings)
            .map(|(b, slot)| {
                let resource = &self.resources[&b.handle];
                let view = match resource {
                    Resource::Texture(t) => {
                        let view = View::of_words(b.offset, b.size);
                        Some(t.view(view, view_dimension(slot.kind), slot.kind.is_storage()))
                    }
                    _ => None,
                };
                (resource, view)
            })
            .collect();
        let mut entries = Vec::with_capacity(
            bindings.len() + usize::from(p.uniform.is_some()) + usize::from(p.debug_flag.is_some()),
        );
        if let Some((binding, size)) = p.uniform {
            entries.push(wrela_gpu::BindGroupEntry {
                binding,
                resource: wrela_gpu::Resource::Buffer {
                    buffer: &self.ring.buffer,
                    offset: 0,
                    size: Some(u64::from(size)),
                },
            });
        }
        for ((b, slot), (resource, view)) in bindings.iter().zip(&p.bindings).zip(&resources) {
            let resource = match (resource, view) {
                (_, Some(view)) => wrela_gpu::Resource::View(view),
                (Resource::Buffer(buffer), None) => wrela_gpu::Resource::Buffer {
                    buffer,
                    offset: u64::from(b.offset),
                    // A size of 0 binds the rest of the buffer.
                    size: (b.size != 0).then_some(u64::from(b.size)),
                },
                (Resource::Sampler(s), None) => wrela_gpu::Resource::Sampler(s),
                (Resource::Texture(_), None) => unreachable!("a texture's view is made above"),
            };
            entries.push(wrela_gpu::BindGroupEntry { binding: slot.binding, resource });
        }
        if let (Some(binding), Some(flag)) = (p.debug_flag, &self.debug_flag) {
            let resource =
                wrela_gpu::Resource::Buffer { buffer: &flag.buffer, offset: 0, size: None };
            entries.push(wrela_gpu::BindGroupEntry { binding, resource });
        }
        let bg = self.device.create_bind_group(&p.layout, &entries);
        // The reverse index holds this key once per resource. Share its binding array rather
        // than copying the whole array for every resource in it.
        let key: Arc<[Binding]> = bindings.into();
        for b in bindings {
            self.bound_in.entry(b.handle).or_default().insert((pipeline, key.clone()));
        }
        self.bind_groups[pipeline as usize].insert(key, bg.clone());
        bg
    }

    /// Forgets a destroyed resource, and the cached bind groups it's in. Work already recorded
    /// holds its own references until the GPU is done.
    pub(super) fn destroy(&mut self, handle: u32) {
        if self.gone.len() >= GONE_KEPT {
            self.gone.clear();
        }
        self.gone.insert(handle, (self.frame, self.calls));
        let removed_res = self.resources.remove(&handle);
        let removed_made = self.remove_made(handle);
        // Live `vram_alias` transient resource pooling: recycle destroyed transient/frame-scoped
        // GPU textures and scratch buffers up to 32 MiB (capped at 16 pooled allocations total)
        // so non-overlapping transient allocations reuse backing VRAM without re-allocating.
        const MAX_POOL_BYTES: u64 = 32 << 20;
        const MAX_POOL_ITEMS: usize = 16;
        match (removed_res, removed_made) {
            (
                Some(Resource::Texture(Texture { texture, .. })),
                Some(Made::Texture { size, format, writable, transient, kind, levels }),
            ) => {
                let bytes = u64::from(size[0])
                    * u64::from(size[1])
                    * u64::from(size[2].max(1))
                    * u64::from(format.bytes_per_texel().max(1));
                let pooled_count: usize = self.transient_tex_pool.values().map(Vec::len).sum();
                if bytes <= MAX_POOL_BYTES && pooled_count < MAX_POOL_ITEMS {
                    self.transient_tex_pool
                        .entry((size, format, writable, transient, kind, levels))
                        .or_default()
                        .push(texture);
                }
            }
            (Some(Resource::Buffer(buffer)), Some(Made::Buffer { size })) => {
                let pooled_count: usize = self.transient_buf_pool.values().map(Vec::len).sum();
                if u64::from(size) <= MAX_POOL_BYTES && pooled_count < MAX_POOL_ITEMS {
                    self.transient_buf_pool.entry(size).or_default().push(buffer);
                }
            }
            _ => {}
        }
        for group in self.bound_in.remove(&handle).unwrap_or_default() {
            for other in group.1.iter().filter(|b| b.handle != handle) {
                if let Some(groups) = self.bound_in.get_mut(&other.handle) {
                    groups.remove(&group);
                }
            }
            self.bind_groups[group.0 as usize].remove(&group.1);
        }
    }

    /// Makes room for `bytes` more uniform bytes (counted with alignment) in this submission,
    /// flushing first or growing the ring if it must. Call before recording the work that uses
    /// them, since a flush submits what's recorded.
    pub(super) fn reserve_uniforms(&mut self, opcode: Opcode, bytes: u64) -> Result<()> {
        let start = align_to(self.ring.staging.len() as u64, self.align);
        if start + bytes <= self.ring.capacity() {
            return Ok(());
        }
        self.flush()?;
        // Grown whenever it runs out, not only for a request larger than it: a ring a frame
        // overflows submits, and waits, again every frame (64 walking bodies, 1,284 draws: the
        // Radeon's frame spent most of its 250 ms of recording waiting so). Doubled, a frame's
        // uniforms fit in a few frames' time and are submitted once.
        if start + bytes > self.ring.capacity() {
            if !self.ring.grow_to_fit(&self.device, bytes, self.limits.max_buffer_size) {
                return Err(Error::command(
                    opcode,
                    format!("{bytes} uniform bytes in one submission is over the limit"),
                ));
            }
            // Cached bind groups point at the old ring.
            self.bind_groups.iter_mut().for_each(HashMap::clear);
            self.bound_in.clear();
        }
        Ok(())
    }

    /// Appends uniform bytes to this submission's slice of the ring; returns their offset.
    /// [`Gpu::reserve_uniforms`] must have made room.
    pub(super) fn push_uniforms(&mut self, bytes: &[u8]) -> Option<u32> {
        if bytes.is_empty() {
            return None;
        }
        let offset = align_to(self.ring.staging.len() as u64, self.align);
        debug_assert!(offset + bytes.len() as u64 <= self.ring.capacity());
        self.ring.staging.resize(offset as usize, 0);
        self.ring.staging.extend_from_slice(bytes);
        Some(offset as u32)
    }

    pub(super) fn aligned(&self, len: usize) -> u64 {
        align_to(len as u64, self.align)
    }

    pub(super) fn create_buffer(&mut self, handle: u32, size: u32) {
        self.insert_made(handle, Made::Buffer { size });
        let buffer = if let Some(reused) =
            self.transient_buf_pool.get_mut(&size).and_then(Vec::pop)
        {
            self.vram_alias_reused_bytes =
                self.vram_alias_reused_bytes.saturating_add(u64::from(size));
            reused
        } else {
            self.device.create_buffer(&wrela_gpu::BufferDesc {
                label: &format!("buffer {handle}"),
                size: u64::from(size),
                mappable: false,
            })
        };
        self.resources.insert(handle, Resource::Buffer(buffer));
        self.record_vram_peak();
    }

    /// A texture `size[0]` × `size[1]` of `kind`, `size[2]` deep (a 3D one) or layers (an
    /// array's, a cube's 6, a 2D one's 1), with `levels` mip levels.
    pub(super) fn create_texture(
        &mut self,
        handle: u32,
        size: [u32; 3],
        format: TextureFormat,
        writable: bool,
        transient: bool,
        kind: TextureKind,
        levels: u32,
    ) {
        self.insert_made(handle, Made::Texture { size, format, writable, transient, kind, levels });
        let pool_key = (size, format, writable, transient, kind, levels);
        let texture = if let Some(reused) =
            self.transient_tex_pool.get_mut(&pool_key).and_then(Vec::pop)
        {
            let bytes = u64::from(size[0])
                * u64::from(size[1])
                * u64::from(size[2].max(1))
                * u64::from(format.bytes_per_texel().max(1));
            self.vram_alias_reused_bytes = self.vram_alias_reused_bytes.saturating_add(bytes);
            reused
        } else {
            let [width, height, depth] = size;
            let three = kind == TextureKind::D3;
            let features = self.device.features();
            let usage = if transient {
                wrela_gpu::TextureUsage {
                    sampled: false,
                    copy_src: false,
                    render: true,
                    copy_dst: false,
                    storage: false,
                    transient: true,
                }
            } else {
                wrela_gpu::TextureUsage {
                    sampled: true,
                    copy_src: true,
                    render: !three && format.info().renderable.on(|f| features.has(f)),
                    copy_dst: !format.is_depth(),
                    // Only where kernels write it: a storage texture may give up the GPU's compression
                    // of what's drawn into it.
                    storage: writable,
                    transient: false,
                }
            };
            self.device.create_texture(&wrela_gpu::TextureDesc {
                label: &format!("texture {handle}"),
                width,
                height,
                depth_or_layers: depth.max(1),
                levels,
                dimension: if three {
                    wrela_gpu::TextureDimension::D3
                } else {
                    wrela_gpu::TextureDimension::D2
                },
                format,
                usage,
            })
        };
        let views = std::cell::RefCell::new(HashMap::new());
        self.resources.insert(handle, Resource::Texture(Texture { texture, format, views }));
        self.record_vram_peak();
    }

    pub(super) fn create_sampler(
        &mut self,
        handle: u32,
        linear: bool,
        repeat: bool,
        compare: Option<Compare>,
        mip_linear: bool,
        anisotropy: u32,
    ) {
        self.insert_made(handle, Made::Sampler { linear, repeat, compare, mip_linear, anisotropy });
        let sampler = self.device.create_sampler(&wrela_gpu::SamplerDesc {
            linear,
            repeat,
            mip_linear,
            anisotropy: anisotropy.clamp(1, 16) as u16,
            compare,
        });
        self.resources.insert(handle, Resource::Sampler(sampler));
    }

    /// Records a copy from the upload ring ([`Ring`]): the stream's writes are whole words, as a
    /// copy moves. A very big one goes through the queue after what's recorded is submitted.
    pub(super) fn write_buffer(&mut self, handle: u32, offset: u32, data: &[u8]) -> Result<()> {
        if data.is_empty() {
            return Ok(());
        }
        let len = data.len() as u64;
        if len > u64::from(stream::UPLOAD_MAX) {
            // Work recorded before this write must see the old contents.
            self.flush()?;
            self.device.write_buffer(self.buffer(handle), u64::from(offset), data);
            self.counters.write_buffers += 1;
            self.counters.write_buffer_bytes += len;
            return Ok(());
        }
        let at = self.reserve_upload(len, 1)?;
        self.upload.staging.extend_from_slice(data);
        let mut encoder = self.take_encoder();
        encoder.copy_buffer_to_buffer(
            &self.upload.buffer,
            at,
            self.buffer(handle),
            u64::from(offset),
            len,
        );
        self.encoder = Some(encoder);
        Ok(())
    }

    /// Makes room for an upload, flushing first if necessary. Texture copies need both their
    /// rows and their starting offsets aligned; buffer copies already carry aligned lengths.
    pub(super) fn reserve_upload(&mut self, bytes: u64, alignment: u64) -> Result<u64> {
        let at = align_to(self.upload.staging.len() as u64, alignment);
        if at + bytes <= self.upload.capacity() {
            return Ok(at);
        }
        self.flush()?;
        if bytes > self.upload.capacity() {
            self.upload.grow_to_fit(&self.device, bytes, u64::MAX);
        }
        Ok(0)
    }

    /// Texels into level `level`, layer `layer` of a texture: `size` texels from `origin`, rows
    /// of blocks of a compressed format.
    pub(super) fn write_texture(
        &mut self,
        handle: u32,
        level: u32,
        layer: u32,
        origin: [u32; 2],
        size: [u32; 2],
        data: &[u8],
    ) -> Result<()> {
        if data.is_empty() {
            return Ok(());
        }
        let format = self.texture(handle).format;
        let row = format.bytes_of(size[0], 1);
        let rows = size[1].div_ceil(format.block());
        let padded = align_to(row, u64::from(wrela_gpu::COPY_BYTES_PER_ROW_ALIGNMENT));
        let bytes = padded * u64::from(rows);
        let extent = whole_blocks(format, size[0], size[1]);
        let [x, y] = origin;
        if bytes > u64::from(stream::UPLOAD_MAX) {
            self.flush()?;
            self.device.write_texture(
                self.image_copy(handle, level, layer, x, y),
                data,
                row as u32,
                rows,
                extent,
            );
            self.counters.write_textures += 1;
            return Ok(());
        }
        let at = self.reserve_upload(bytes, u64::from(wrela_gpu::COPY_BYTES_PER_ROW_ALIGNMENT))?;
        self.upload.staging.resize(at as usize, 0);
        if row == padded {
            self.upload.staging.extend_from_slice(data);
        } else {
            self.upload.staging.resize((at + bytes) as usize, 0);
            for (source, target) in data
                .chunks_exact(row as usize)
                .zip(self.upload.staging[at as usize..].chunks_exact_mut(padded as usize))
            {
                target[..row as usize].copy_from_slice(source);
            }
        }
        let mut encoder = self.take_encoder();
        encoder.copy_buffer_to_texture(
            wrela_gpu::BufferCopy {
                buffer: &self.upload.buffer,
                offset: at,
                bytes_per_row: padded as u32,
                rows_per_image: rows,
            },
            self.image_copy(handle, level, layer, x, y),
            extent,
        );
        self.encoder = Some(encoder);
        Ok(())
    }

    /// One level and layer of a texture, as a copy names it, from its corner.
    pub(super) fn image_copy(
        &self,
        texture: u32,
        level: u32,
        layer: u32,
        x: u32,
        y: u32,
    ) -> wrela_gpu::TextureCopy<'_> {
        wrela_gpu::TextureCopy {
            texture: &self.texture(texture).texture,
            level,
            origin: [x, y, layer],
            depth_only: false,
        }
    }

    pub(super) fn copy_texture(&mut self, source: &TexelRect, destination: &stream::TexelAt) {
        let mut encoder = self.take_encoder();
        let extent = whole_blocks(self.texture(source.texture).format, source.width, source.height);
        let (s, d) = (source, destination);
        encoder.copy_texture_to_texture(
            self.image_copy(s.texture, s.level, s.layer, s.x, s.y),
            self.image_copy(d.texture, d.level, d.layer, d.x, d.y),
            extent,
        );
        self.encoder = Some(encoder);
    }

    /// A copy between a texture's rectangle `r` and a buffer's rows from `offset`,
    /// `bytes_per_row` apart: into the buffer (`to_buffer`), or out of it.
    pub(super) fn copy_rows(
        &mut self,
        r: &TexelRect,
        buffer: u32,
        offset: u32,
        bytes_per_row: u32,
        to_buffer: bool,
    ) {
        let mut encoder = self.take_encoder();
        let format = self.texture(r.texture).format;
        let extent = whole_blocks(format, r.width, r.height);
        let rows = r.height.div_ceil(format.block());
        let rows = wrela_gpu::BufferCopy {
            buffer: self.buffer(buffer),
            offset: u64::from(offset),
            bytes_per_row,
            rows_per_image: rows,
        };
        let image = self.image_copy(r.texture, r.level, r.layer, r.x, r.y);
        if to_buffer {
            encoder.copy_texture_to_buffer(image, rows, extent);
        } else {
            encoder.copy_buffer_to_texture(rows, image, extent);
        }
        self.encoder = Some(encoder);
    }

    pub(super) fn copy_buffer(&mut self, from: u32, from_offset: u32, to: u32, to_offset: u32, size: u32) {
        let mut encoder = self.take_encoder();
        encoder.copy_buffer_to_buffer(
            self.buffer(from),
            u64::from(from_offset),
            self.buffer(to),
            u64::from(to_offset),
            u64::from(size),
        );
        self.encoder = Some(encoder);
    }

    /// The handles of the buffers that exist, oldest first: for tests.
    pub(crate) fn buffers(&self) -> Vec<u32> {
        let mut out: Vec<u32> = self
            .resources
            .iter()
            .filter(|(_, r)| matches!(r, Resource::Buffer(_)))
            .map(|(&h, _)| h)
            .collect();
        // Handles are given in order and never reused.
        out.sort_unstable();
        out
    }

    /// A buffer's size in bytes.
    pub(crate) fn buffer_size(&self, handle: u32) -> Result<u64> {
        match self.resources.get(&handle) {
            Some(Resource::Buffer(b)) => Ok(b.size()),
            _ => Err(self.no_buffer(handle)),
        }
    }

    /// What a command naming `handle` as a buffer finds instead: a texture or a sampler, or a
    /// handle destroyed (when), or one never made on this device.
    pub(super) fn no_buffer(&self, handle: u32) -> Error {
        let what = match (self.resources.get(&handle), self.gone.get(&handle)) {
            (Some(Resource::Texture(_)), _) => "it is a texture".to_string(),
            (Some(Resource::Sampler(_)), _) => "it is a sampler".to_string(),
            (_, Some((frame, call))) => format!(
                "it was destroyed in frame {frame} (call {call}; this is frame {}, call {})",
                self.frame, self.calls
            ),
            _ => format!(
                "no buffer was made with it on this device (frame {}, call {}, device epoch {})",
                self.frame, self.calls, self.program_limits.epoch
            ),
        };
        Error::Gpu(format!("there's no buffer {handle}: {what}"))
    }

    /// Cumulative bytes satisfied by the live `vram_alias` transient resource pool.
    pub(crate) fn vram_alias_reused_bytes(&self) -> u64 {
        self.vram_alias_reused_bytes
    }

}
