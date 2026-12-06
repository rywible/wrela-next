//! GPU readbacks, screen and render-target capture, AOV export, and debug-flag ring inspection.

use super::*;

/// One texel of `format` (its bytes, little-endian) as RGBA8, as [`Gpu::read_target`] gives it.
pub(super) fn as_rgba8(format: TextureFormat, t: &[u8]) -> [u8; 4] {
    let unit = |x: f32| (x.clamp(0.0, 1.0) * 255.0).round() as u8;
    let half = |i: usize| f16_to_f32(u16::from_le_bytes([t[i], t[i + 1]]));
    let single = |i: usize| f32::from_le_bytes([t[i], t[i + 1], t[i + 2], t[i + 3]]);
    match format {
        TextureFormat::Rgba8 => [t[0], t[1], t[2], t[3]],
        TextureFormat::Rgba16Float => [unit(half(0)), unit(half(2)), unit(half(4)), unit(half(6))],
        TextureFormat::Rg16Float => [unit(half(0)), unit(half(2)), 0, 255],
        TextureFormat::R16Float => {
            let g = unit(half(0));
            [g, g, g, 255]
        }
        TextureFormat::R32Float | TextureFormat::Depth32Float => {
            let g = unit(single(0));
            [g, g, g, 255]
        }
        TextureFormat::R32Uint | TextureFormat::Rg32Uint => [0, 0, 0, 255],
        TextureFormat::R8 => [t[0], t[0], t[0], 255],
        TextureFormat::Rg8 => [t[0], t[1], 0, 255],
        TextureFormat::Rgb10a2 => {
            let w = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            let c = |shift: u32| unit((w >> shift & 1023) as f32 / 1023.0);
            [c(0), c(10), c(20), unit((w >> 30) as f32 / 3.0)]
        }
        TextureFormat::Rg32Float => [unit(single(0)), unit(single(4)), 0, 255],
        TextureFormat::Rgba32Float => {
            [unit(single(0)), unit(single(4)), unit(single(8)), unit(single(12))]
        }
        TextureFormat::Rg11b10Float => {
            let w = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            let small = |bits: u32, mantissa: u32| {
                let e = (bits >> mantissa) as i32;
                let m = (bits & ((1 << mantissa) - 1)) as f32 / (1 << mantissa) as f32;
                match e {
                    0 => m * 2f32.powi(-14),
                    31 => f32::INFINITY,
                    e => (1.0 + m) * 2f32.powi(e - 15),
                }
            };
            [unit(small(w & 2047, 6)), unit(small(w >> 11 & 2047, 6)), unit(small(w >> 22, 5)), 255]
        }
        // A compressed format is never a pass's target, which is what's read back.
        TextureFormat::Bc1
        | TextureFormat::Bc4
        | TextureFormat::Bc5
        | TextureFormat::Bc7
        | TextureFormat::Etc2Rgb8
        | TextureFormat::Astc4x4 => [0, 0, 0, 255],
    }
}

/// An IEEE-754 binary16 half's value, converted directly via bit manipulation (no `powi`).
pub(super) fn f16_to_f32(h: u16) -> f32 {
    let sign = u32::from(h & 0x8000) << 16;
    let exp = u32::from((h >> 10) & 0x1f);
    let frac = u32::from(h & 0x03ff);
    let bits = match exp {
        0 => {
            if frac == 0 {
                sign
            } else {
                let shift = frac.leading_zeros() - 21;
                let norm_exp = 113u32 - shift;
                let norm_frac = (frac << shift) & 0x03ff;
                sign | (norm_exp << 23) | (norm_frac << 13)
            }
        }
        31 => sign | 0x7f80_0000 | (frac << 13),
        _ => sign | ((exp + 112) << 23) | (frac << 13),
    };
    f32::from_bits(bits)
}

/// The flag's bit that says a lane ran out of fuel (`ir::fuel::FUEL_BIT`).
pub(super) const IR_FUEL_BIT: u32 = 1 << 31;

/// The flag a debug build's bounds checks set, and the buffer it's read back through, made
/// once.
pub(super) struct DebugFlag {
    pub(super) buffer: wrela_gpu::Buffer,
    /// Copies of the flag, one a frame, `FLAG_RING` of them: a frame's is read once its work is
    /// done, so no frame waits for the GPU to read it.
    pub(super) ring: wrela_gpu::Buffer,
    pub(super) next: u64,
    /// The copy recorded in the frame being submitted: its slot, and the draws whose arguments
    /// it holds.
    pub(super) queued: Option<(u64, Vec<Drawn>)>,
    /// The copies submitted and not yet read: the submission that holds each, its slot, its
    /// frame and the draws whose arguments it holds.
    pub(super) pending: std::collections::VecDeque<(wrela_gpu::SubmissionIndex, u64, usize, Vec<Drawn>)>,
    /// The name each pipeline's last pass or dispatch had (a fault names it).
    pub(super) labels: HashMap<u32, Arc<str>>,
    /// The buffer's words: 1, the flag; in a counting build, then each pipeline's tally
    /// (`Manifest::tally_words`), copied with the flag each frame and zeroed after the copy
    /// from `zeros`, so each frame's copy holds its own.
    pub(super) words: u64,
    pub(super) zeros: Option<wrela_gpu::Buffer>,
    /// The words of the flag and the tallies: in a counting build, the rest of the buffer
    /// holds, after them, the arguments of each indirect draw of the frame
    /// ([`DRAWN_WORDS`] each, at most [`DRAWN_MOST`]), copied after its pass.
    pub(super) tally: u64,
    /// This frame's indirect draws whose arguments are copied, in order.
    pub(super) drawn: Vec<Drawn>,
}

/// An indirect draw whose arguments a counting run reads back: its pipeline, its pass's label
/// and whether it's indexed (five words of arguments, else four).
pub(super) type Drawn = (u32, Arc<str>, bool);

/// The most indirect draws a frame of a counting run reads the arguments of, and the words each
/// takes (an indexed draw's five).
pub(super) const DRAWN_MOST: u64 = 4096;
pub(super) const DRAWN_WORDS: u64 = 5;

/// How many frames' copies of the flag are kept ([`DebugFlag::ring`]): more than are ever in
/// flight.
pub(super) const FLAG_RING: u64 = 64;

pub(super) fn readback_buffer(device: &wrela_gpu::Device, size: u64) -> wrela_gpu::Buffer {
    device.create_buffer(&wrela_gpu::BufferDesc { label: "readback", size, mappable: true })
}

/// `size` (width, height) texels of `format` from `origin` (x, y, layer) of `texture`'s level
/// `level`, copied back through the readback buffer kept in `slot` (waits for the GPU): its own
/// texels (a depth texture's depth), rows top to bottom with no padding.
pub(super) fn read_rows(
    device: &wrela_gpu::Device,
    slot: &mut Option<wrela_gpu::Buffer>,
    texture: &wrela_gpu::Texture,
    level: u32,
    origin: [u32; 3],
    [width, height]: [u32; 2],
    format: TextureFormat,
) -> Result<Vec<u8>> {
    let row = u64::from(width) * u64::from(format.bytes_per_texel());
    let padded = align_to(row, u64::from(wrela_gpu::COPY_BYTES_PER_ROW_ALIGNMENT));
    let size = padded * u64::from(height);
    let staging = staging(device, slot, size);
    let mut encoder = device.create_command_encoder("read a texture");
    encoder.copy_texture_to_buffer(
        wrela_gpu::TextureCopy {
            texture,
            level,
            origin,
            depth_only: format == TextureFormat::Depth32Float,
        },
        wrela_gpu::BufferCopy {
            buffer: &staging,
            offset: 0,
            bytes_per_row: padded as u32,
            rows_per_image: height,
        },
        [width, height, 1],
    );
    device.submit(vec![encoder.finish()]);
    map_read_with(&staging, size, |bytes| {
        let mut out = Vec::with_capacity((row * u64::from(height)) as usize);
        for padded_row in bytes.chunks_exact(padded as usize) {
            out.extend_from_slice(&padded_row[..row as usize]);
        }
        out
    })
}

/// The readback buffer kept in `slot` if it holds `size` bytes, else a new one that replaces it.
pub(super) fn staging(
    device: &wrela_gpu::Device,
    slot: &mut Option<wrela_gpu::Buffer>,
    size: u64,
) -> wrela_gpu::Buffer {
    match slot {
        Some(buffer) if buffer.size() >= size => buffer.clone(),
        _ => slot.insert(readback_buffer(device, size)).clone(),
    }
}

/// A mappable buffer's first `len` bytes (whole words), converted by `read` directly over the
/// mapped range once the GPU is done with what's submitted (single wait, zero staging copy).
pub(super) fn map_read_with<T>(
    buffer: &wrela_gpu::Buffer,
    len: u64,
    read: impl FnOnce(&[u8]) -> T,
) -> Result<T> {
    crate::cpu_time::blocked(|| buffer.read_with(0, len, read)).map_err(|e| Error::Gpu(e.0))
}

impl Gpu {
    /// The screen as linear floats, RGBA rows top to bottom (waits for the GPU).
    pub(crate) fn read_screen_floats(&mut self) -> Result<Vec<f32>> {
        self.check_debug_flag_now()?;
        self.flush()?;
        let screen =
            self.screen.as_ref().ok_or_else(|| Error::Gpu("there's no screen yet".into()))?;
        let (w, h, format) = (screen.width, screen.height, screen.format);
        let raw = read_rows(
            &self.device,
            &mut self.image_readback,
            &screen.texture,
            0,
            [0, 0, 0],
            [w, h],
            format,
        )?;
        let texel = format.bytes_per_texel() as usize;
        let mut out = Vec::with_capacity((w * h * 4) as usize);
        for t in raw.chunks_exact(texel) {
            if format == TextureFormat::Rgba16Float {
                out.extend(
                    (0..4).map(|k| f16_to_f32(u16::from_le_bytes([t[2 * k], t[2 * k + 1]]))),
                );
            } else {
                out.extend(t.iter().map(|&b| f32::from(b) / 255.0));
            }
        }
        Ok(out)
    }

    /// A buffer's bytes `offset..offset + size`, copied back to the CPU (waits for the GPU).
    pub(crate) fn read_range(&mut self, handle: u32, offset: u32, size: u32) -> Result<Vec<u8>> {
        self.check_debug_flag_now()?;
        self.flush()?;
        let Some(Resource::Buffer(buffer)) = self.resources.get(&handle) else {
            return Err(self.no_buffer(handle));
        };
        let staging = staging(&self.device, &mut self.buffer_readback, u64::from(size.max(4)));
        let bytes = self.copy_back(buffer, u64::from(offset), u64::from(size), &staging)?;
        self.check_errors()?;
        Ok(bytes)
    }

    /// Copies `source`'s bytes `offset..offset + size` to the CPU through `staging`, a
    /// readback buffer at least `size` bytes long, and at least 4 (waits for the GPU).
    pub(super) fn copy_back(
        &self,
        source: &wrela_gpu::Buffer,
        offset: u64,
        size: u64,
        staging: &wrela_gpu::Buffer,
    ) -> Result<Vec<u8>> {
        let mut encoder = self.device.create_command_encoder("read back");
        encoder.copy_buffer_to_buffer(source, offset, staging, 0, size);
        self.device.submit(vec![encoder.finish()]);
        // A read is whole words, and at least one.
        let mapped = align_to(size, wrela_gpu::COPY_BUFFER_ALIGNMENT).clamp(4, staging.size());
        map_read_with(staging, mapped, |bytes| bytes[..size as usize].to_vec())
    }

    /// Copies a whole buffer back to the CPU (waits for the GPU): for tests.
    pub(crate) fn read_buffer(&mut self, handle: u32) -> Result<Vec<u8>> {
        let size = self.buffer_size(handle)? as u32;
        self.read_range(handle, 0, size)
    }

    /// Copies the screen back: RGBA8, rows top to bottom, no padding (waits for the GPU).
    pub(crate) fn read_screen(&mut self) -> Result<Vec<u8>> {
        let screen =
            self.screen.as_ref().ok_or_else(|| Error::Gpu("there's no screen yet".into()))?;
        let (width, height) = (screen.width, screen.height);
        self.read_screen_region([0, 0], [width, height])
    }

    /// Copies the screen's pixels from `corner` (x, y), `size` (width, height) of them, back:
    /// RGBA8, rows top to bottom, no padding (waits for the GPU).
    pub(crate) fn read_screen_region(
        &mut self,
        corner: [u32; 2],
        size: [u32; 2],
    ) -> Result<Vec<u8>> {
        self.check_debug_flag_now()?;
        self.flush()?;
        let screen =
            self.screen.as_ref().ok_or_else(|| Error::Gpu("there's no screen yet".into()))?;
        let ([x, y], [width, height]) = (corner, size);
        let inside = |at: u32, n: u32, of: u32| n > 0 && at.checked_add(n).is_some_and(|e| e <= of);
        if !inside(x, width, screen.width) || !inside(y, height, screen.height) {
            return Err(Error::Gpu(format!(
                "{width}x{height} pixels at ({x}, {y}) aren't all on the {}x{} screen",
                screen.width, screen.height
            )));
        }
        let format = screen.format;
        let raw = read_rows(
            &self.device,
            &mut self.image_readback,
            &screen.texture,
            0,
            [x, y, 0],
            [width, height],
            format,
        )?;
        self.check_errors()?;
        if format == SCREEN_FORMAT {
            return Ok(raw);
        }
        // An HDR screen's half floats as RGBA8, each channel clamped to 0 to 1.
        let texel = format.bytes_per_texel() as usize;
        Ok(raw.chunks_exact(texel).flat_map(|t| as_rgba8(format, t)).collect())
    }

    /// The target of the last pass labelled `label` (`std::gpu::label`) that drew into a texture
    /// (its colour, else its depth: the level and layer it drew into), copied back as RGBA8 rows
    /// top to bottom: an 8-bit texture as it is; a float one's channels clamped to 0 to 1, one
    /// channel grey, two red and green, its alpha opaque unless it has one; a depth texture's
    /// depth grey. That level's width and height too. Waits for the GPU.
    pub(crate) fn read_target(&mut self, label: &str) -> Result<(u32, u32, Vec<u8>)> {
        let (width, height, format, raw) = self.read_target_raw(label)?;
        if format.is_uint() {
            return Err(Error::Gpu(format!(
                "the target of the pass labelled `{label}` holds integers, not an image"
            )));
        }
        let texel = format.bytes_per_texel() as usize;
        let rgba = raw.chunks_exact(texel).flat_map(|t| as_rgba8(format, t)).collect();
        Ok((width, height, rgba))
    }

    /// The labels of the passes that drew into a texture, in the order they last drew
    /// ([`Gpu::read_target`]).
    pub(crate) fn target_labels(&self) -> Vec<String> {
        self.labelled_order.iter().map(|l| l.to_string()).collect()
    }

    /// [`Gpu::read_target`]'s target as its own texels, rows top to bottom with no padding, and
    /// its format: what a comparison of two hosts compares to the bit.
    pub(crate) fn read_target_raw(
        &mut self,
        label: &str,
    ) -> Result<(u32, u32, TextureFormat, Vec<u8>)> {
        self.flush()?;
        let (handle, level, layer) = *self
            .labelled
            .get(label)
            .ok_or_else(|| Error::Gpu(format!("no pass labelled `{label}` drew into a texture")))?;
        let Some(Resource::Texture(Texture { texture, format, .. })) = self.resources.get(&handle)
        else {
            return Err(Error::Gpu(format!(
                "the target of the pass labelled `{label}` was dropped after it"
            )));
        };
        let (width, height) = stream::level_size(texture.width(), texture.height(), level);
        let format = *format;
        if format.is_compressed() {
            return Err(Error::Gpu(format!(
                "the target of the pass labelled `{label}` is compressed, which no pass draws"
            )));
        }
        let raw = read_rows(
            &self.device,
            &mut self.image_readback,
            texture,
            level,
            [0, 0, layer],
            [width, height],
            format,
        )?;
        self.check_errors()?;
        Ok((width, height, format, raw))
    }

    /// Gated `--aov-dir` export (`0 B` / `0 ms` when not invoked): reads back the settled frame's
    /// linear float32 AOVs (`depth`, `world_normal`, `albedo`, `roughness`, `emissive`, `direct`,
    /// `indirect`) directly from live GPU textures and writes standard `.npy` float32 arrays plus
    /// preview `.png` images and `aov_manifest.json` into `dir`.
    pub(crate) fn export_aovs(&mut self, dir: &std::path::Path) -> Result<Vec<String>> {
        self.flush()?;
        std::fs::create_dir_all(dir).map_err(|e| Error::io(dir, e))?;

        let write_npy_f32 = |path: &std::path::Path, shape: &[usize], data: &[f32]| -> Result<()> {
            let shape_s = match shape {
                [h, w] => format!("({h}, {w})"),
                [h, w, c] => format!("({h}, {w}, {c})"),
                _ => format!("({},)", data.len()),
            };
            let mut hdr = format!(
                "{{'descr': '<f4', 'fortran_order': False, 'shape': {shape_s}, }}"
            );
            // NumPy v1.0 header total length (10 + hdr_len) must be a multiple of 64 bytes.
            while (10 + hdr.len() + 1) % 64 != 0 {
                hdr.push(' ');
            }
            hdr.push('\n');
            let mut buf = Vec::with_capacity(10 + hdr.len() + data.len() * 4);
            buf.extend_from_slice(b"\x93NUMPY\x01\x00");
            buf.extend_from_slice(&(hdr.len() as u16).to_le_bytes());
            buf.extend_from_slice(hdr.as_bytes());
            for &v in data {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            std::fs::write(path, buf).map_err(|e| Error::io(path, e))
        };

        let read_tex_layer = |gpu: &mut Gpu, handle: u32, layer: u32| -> Result<(u32, u32, TextureFormat, Vec<u8>)> {
            let (tex, fmt, w, h) = match gpu.resources.get(&handle) {
                Some(Resource::Texture(Texture { texture, format, .. })) => {
                    (texture.clone(), *format, texture.width(), texture.height())
                }
                _ => return Err(Error::Gpu(format!("AOV texture handle {handle} missing"))),
            };
            let raw = read_rows(
                &gpu.device,
                &mut gpu.image_readback,
                &tex,
                0,
                [0, 0, layer],
                [w, h],
                fmt,
            )?;
            Ok((w, h, fmt, raw))
        };

        // Locate live AOV textures deterministically by recorded pass label and format/shape.
        let mut place_handle: Option<u32> = None;
        let mut gbuf_ac_handle: Option<u32> = None;
        let mut gbuf_bn_handle: Option<u32> = None;
        let mut direct_handle: Option<u32> = None;
        let mut indirect_handle: Option<u32> = None;

        for (lbl, handles) in &self.labelled_storage {
            for &h in handles {
                if let Some(Made::Texture { size, format, kind, .. }) = self.made.get(&h) {
                    if *format == TextureFormat::Rg32Uint
                        && *kind == TextureKind::D2
                        && (lbl.contains("resolve") || lbl.contains("place") || (lbl.contains("eye") && place_handle.is_none()))
                    {
                        place_handle = Some(h);
                    }
                    if *format == TextureFormat::Rgba8
                        && *kind == TextureKind::Array
                        && size[2] >= 2
                        && (lbl.contains("finish") || lbl.contains("resolve") || gbuf_ac_handle.is_none())
                    {
                        gbuf_ac_handle = Some(h);
                    }
                    if *format == TextureFormat::Rgba16Float
                        && *kind == TextureKind::Array
                        && size[2] >= 2
                        && (lbl.contains("finish") || lbl.contains("resolve") || gbuf_bn_handle.is_none())
                    {
                        gbuf_bn_handle = Some(h);
                    }
                    if *format == TextureFormat::R32Uint
                        && *kind == TextureKind::D2
                        && (lbl.contains("light") || lbl.contains("reflect") || lbl.contains("lit"))
                    {
                        direct_handle = Some(h);
                    }
                    if *format == TextureFormat::Rgba16Float
                        && *kind == TextureKind::D2
                        && (lbl.contains("ao") || lbl.contains("rc") || lbl.contains("radiance"))
                    {
                        indirect_handle = Some(h);
                    }
                }
            }
        }
        // Fallback scan over labelled render targets & live resources.
        for lbl in self.labelled_order.iter().rev() {
            if let Some(&(h, _, _)) = self.labelled.get(lbl)
                && let Some(Made::Texture { format, kind, .. }) = self.made.get(&h)
            {
                if place_handle.is_none()
                    && *format == TextureFormat::Rg32Uint
                    && *kind == TextureKind::D2
                    && !lbl.contains("sun")
                {
                    place_handle = Some(h);
                }
                if direct_handle.is_none()
                    && *format == TextureFormat::R32Uint
                    && *kind == TextureKind::D2
                    && (lbl.contains("lit") || lbl.contains("light") || lbl.contains("reflect") || lbl.contains("refract"))
                {
                    direct_handle = Some(h);
                }
                if indirect_handle.is_none()
                    && *format == TextureFormat::Rgba16Float
                    && *kind == TextureKind::D2
                    && (lbl.contains("ao") || lbl.contains("rc") || lbl.contains("radiance"))
                {
                    indirect_handle = Some(h);
                }
            }
        }
        if gbuf_ac_handle.is_none() {
            gbuf_ac_handle = self.made.iter().find_map(|(&h, m)| match m {
                Made::Texture { size, format: TextureFormat::Rgba8, kind: TextureKind::Array, .. }
                    if size[2] >= 2 && self.resources.contains_key(&h) =>
                {
                    Some(h)
                }
                _ => None,
            });
        }
        if gbuf_bn_handle.is_none() {
            gbuf_bn_handle = self.made.iter().find_map(|(&h, m)| match m {
                Made::Texture { size, format: TextureFormat::Rgba16Float, kind: TextureKind::Array, .. }
                    if size[2] >= 2 && self.resources.contains_key(&h) =>
                {
                    Some(h)
                }
                _ => None,
            });
        }

        let mut exported = Vec::new();
        let decode_rgba16f = |raw: &[u8]| -> Vec<[f32; 4]> {
            raw.chunks_exact(8)
                .map(|c| {
                    [
                        f16_to_f32(u16::from_le_bytes([c[0], c[1]])),
                        f16_to_f32(u16::from_le_bytes([c[2], c[3]])),
                        f16_to_f32(u16::from_le_bytes([c[4], c[5]])),
                        f16_to_f32(u16::from_le_bytes([c[6], c[7]])),
                    ]
                })
                .collect()
        };
        let decode_oct32 = |bits: u32| -> [f32; 3] {
            let px = (((bits & 65535) as i32) - 32768) as f32 / 32767.0;
            let py = (((bits >> 16) as i32) - 32768) as f32 / 32767.0;
            let nz = 1.0 - px.abs() - py.abs();
            let (nx, ny) = if nz < 0.0 {
                let sx = if px >= 0.0 { 1.0 } else { -1.0 };
                let sy = if py >= 0.0 { 1.0 } else { -1.0 };
                ((1.0 - py.abs()) * sx, (1.0 - px.abs()) * sy)
            } else {
                (px, py)
            };
            let len = (nx * nx + ny * ny + nz * nz).sqrt().max(1e-12);
            [nx / len, ny / len, nz / len]
        };
        let decode_rgb9e5 = |bits: u32| -> [f32; 3] {
            let e = (bits >> 27) & 31;
            let scale = f32::from_bits((103 + e) << 23);
            [
                ((bits & 511) as f32) * scale,
                (((bits >> 9) & 511) as f32) * scale,
                (((bits >> 18) & 511) as f32) * scale,
            ]
        };

        if let Some(h) = place_handle
            && let Ok((w, hh, TextureFormat::Rg32Uint, raw)) = read_tex_layer(self, h, 0)
        {
            let npix = (w as usize) * (hh as usize);
            let mut depth = Vec::with_capacity(npix);
            let mut normal = Vec::with_capacity(npix * 3);
            let mut depth_rgba = Vec::with_capacity(npix * 4);
            let mut norm_rgba = Vec::with_capacity(npix * 4);
            for px in raw.chunks_exact(8) {
                let oct_bits = u32::from_le_bytes([px[0], px[1], px[2], px[3]]);
                let d = f32::from_le_bytes([px[4], px[5], px[6], px[7]]);
                let [nx, ny, nz] = if d > 0.0 { decode_oct32(oct_bits) } else { [0.0, 0.0, 0.0] };
                depth.push(d);
                normal.extend_from_slice(&[nx, ny, nz]);
                let dv = if d > 0.0 && d < 1e4 {
                    ((1.0 / (1.0 + d * 0.15)).clamp(0.0, 1.0) * 255.0) as u8
                } else {
                    0
                };
                depth_rgba.extend_from_slice(&[dv, dv, dv, 255]);
                let enc = |v: f32| ((v * 0.5 + 0.5).clamp(0.0, 1.0) * 255.0) as u8;
                norm_rgba.extend_from_slice(&[enc(nx), enc(ny), enc(nz), 255]);
            }
            write_npy_f32(&dir.join("depth.npy"), &[hh as usize, w as usize], &depth)?;
            write_npy_f32(&dir.join("world_normal.npy"), &[hh as usize, w as usize, 3], &normal)?;
            let _ = crate::image::write_png(&dir.join("depth.png"), w, hh, &depth_rgba);
            let _ = crate::image::write_png(&dir.join("world_normal.png"), w, hh, &norm_rgba);
            exported.push("depth.npy".into());
            exported.push("world_normal.npy".into());
        }

        if let Some(h) = gbuf_ac_handle
            && let Ok((w, hh, TextureFormat::Rgba8, raw0)) = read_tex_layer(self, h, 0)
        {
            let npix = (w as usize) * (hh as usize);
            let mut albedo = Vec::with_capacity(npix * 3);
            let mut rough = Vec::with_capacity(npix);
            let mut alb_rgba = Vec::with_capacity(npix * 4);
            let mut rgh_rgba = Vec::with_capacity(npix * 4);
            for px in raw0.chunks_exact(4) {
                let s0 = f32::from(px[0]) / 255.0;
                let s1 = f32::from(px[1]) / 255.0;
                let s2 = f32::from(px[2]) / 255.0;
                let r = f32::from(px[3]) / 255.0;
                let (a0, a1, a2) = (s0 * s0, s1 * s1, s2 * s2);
                albedo.extend_from_slice(&[a0, a1, a2]);
                rough.push(r);
                let u = |v: f32| (v.clamp(0.0, 1.0) * 255.0) as u8;
                alb_rgba.extend_from_slice(&[u(a0), u(a1), u(a2), 255]);
                rgh_rgba.extend_from_slice(&[px[3], px[3], px[3], 255]);
            }
            write_npy_f32(&dir.join("albedo.npy"), &[hh as usize, w as usize, 3], &albedo)?;
            write_npy_f32(&dir.join("roughness.npy"), &[hh as usize, w as usize], &rough)?;
            let _ = crate::image::write_png(&dir.join("albedo.png"), w, hh, &alb_rgba);
            let _ = crate::image::write_png(&dir.join("roughness.png"), w, hh, &rgh_rgba);
            exported.push("albedo.npy".into());
            exported.push("roughness.npy".into());
        }

        if let Some(h) = gbuf_bn_handle
            && let Ok((w, hh, TextureFormat::Rgba16Float, raw0)) = read_tex_layer(self, h, 0)
        {
            let px0 = decode_rgba16f(&raw0);
            let mut emissive = Vec::with_capacity(px0.len() * 3);
            for p in &px0 {
                emissive.extend_from_slice(&[p[0], p[1], p[2]]);
            }
            write_npy_f32(&dir.join("emissive.npy"), &[hh as usize, w as usize, 3], &emissive)?;
            exported.push("emissive.npy".into());
        }

        if let Some(h) = direct_handle
            && let Ok((w, hh, TextureFormat::R32Uint, raw)) = read_tex_layer(self, h, 0)
        {
            let npix = (w as usize) * (hh as usize);
            let mut direct = Vec::with_capacity(npix * 3);
            for px in raw.chunks_exact(4) {
                let rgb = decode_rgb9e5(u32::from_le_bytes([px[0], px[1], px[2], px[3]]));
                direct.extend_from_slice(&rgb);
            }
            write_npy_f32(&dir.join("direct.npy"), &[hh as usize, w as usize, 3], &direct)?;
            exported.push("direct.npy".into());
        }

        if let Some(h) = indirect_handle
            && let Ok((w, hh, TextureFormat::Rgba16Float, raw)) = read_tex_layer(self, h, 0)
        {
            let px = decode_rgba16f(&raw);
            let mut indirect = Vec::with_capacity(px.len() * 3);
            for p in &px {
                indirect.extend_from_slice(&[p[0], p[1], p[2]]);
            }
            write_npy_f32(&dir.join("indirect.npy"), &[hh as usize, w as usize, 3], &indirect)?;
            exported.push("indirect.npy".into());
        }

        let manifest = serde_json::json!({ "aovs": exported });
        let mpath = dir.join("aov_manifest.json");
        std::fs::write(&mpath, serde_json::to_string_pretty(&manifest).unwrap_or_default())
            .map_err(|e| Error::io(&mpath, e))?;
        self.check_errors()?;
        Ok(exported)
    }

    /// Records a copy of the flag into the next slot of its ring, in `encoder` (the frame's last
    /// work): read once it's done ([`Gpu::check_debug_flag`]).
    pub(super) fn copy_flag(&mut self, encoder: &mut wrela_gpu::CommandEncoder) {
        if let Some(f) = &mut self.debug_flag {
            let slot = f.next % FLAG_RING;
            f.next += 1;
            let bytes = 4 * f.words;
            encoder.copy_buffer_to_buffer(&f.buffer, 0, &f.ring, slot * bytes, bytes);
            if let Some(z) = &f.zeros {
                encoder.copy_buffer_to_buffer(z, 0, &f.buffer, 4, bytes - 4);
            }
            f.queued = Some((slot, std::mem::take(&mut f.drawn)));
        }
    }

    /// The copy recorded by [`Gpu::copy_flag`] was submitted, in the device's latest submission.
    pub(super) fn flag_submitted(&mut self) {
        let (frame, last) = (self.frame, self.device.submitted());
        if let Some(f) = &mut self.debug_flag
            && let Some((slot, drawn)) = f.queued.take()
        {
            f.pending.push_back((last, slot, frame, drawn));
        }
    }

    /// The flag now: every copy submitted read, waiting for the GPU (before a readback, so what
    /// is read back is never used as if whole when a lane ran out).
    pub(super) fn check_debug_flag_now(&mut self) -> Result<()> {
        if self.debug_flag.is_none() {
            return Ok(());
        }
        let mut encoder = self.take_encoder();
        self.copy_flag(&mut encoder);
        self.encoder = Some(encoder);
        self.flush()?;
        self.upload.shrink_if_over(&self.device, UPLOAD_RING_CAP);
        self.record_vram_peak();
        self.flag_submitted();
        wait(&self.device);
        self.check_debug_flag()
    }

    /// Reads each copy of the flag whose frame's work is done: a lane that ran out of fuel, or
    /// (a debug build's) an index out of range, ends the run naming its pipeline.
    pub(super) fn check_debug_flag(&mut self) -> Result<()> {
        let done = self.device.completed();
        let Some(f) = &mut self.debug_flag else { return Ok(()) };
        let mut found = None;
        while let Some(&(at, slot, frame, _)) = f.pending.front() {
            if at > done {
                break;
            }
            let Some((_, _, _, drawn)) = f.pending.pop_front() else { break };
            let b = f.ring.read(slot * 4 * f.words, 4 * f.words).map_err(|e| Error::Gpu(e.0))?;
            let code = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
            // A counting build's tallies: each pipeline's work this frame, its low word and the
            // carries out of it (`wrela_ir::tally`).
            if f.words > 1 {
                let word = |i: usize| {
                    u64::from(u32::from_le_bytes([
                        b[4 * i],
                        b[4 * i + 1],
                        b[4 * i + 2],
                        b[4 * i + 3],
                    ]))
                };
                let per = wrela_abi::TALLY_WORDS as usize;
                let mut frame_rows: Vec<TallyRow> = Vec::new();
                for (k, p) in self.pipelines.iter().enumerate() {
                    let lo = 1 + per * k;
                    if lo + per > f.tally as usize {
                        break;
                    }
                    let work = (word(lo + 1) << 32) | word(lo);
                    let invocations = (word(lo + 3) << 32) | word(lo + 2);
                    let stream = (word(lo + 5) << 32) | word(lo + 4);
                    let mem_bytes = (word(lo + 7) << 32) | word(lo + 6);
                    let tex_ops = (word(lo + 9) << 32) | word(lo + 8);
                    let atomic_ops = (word(lo + 11) << 32) | word(lo + 10);
                    let lines_64 = (word(lo + 13) << 32) | word(lo + 12);
                    let lines_128 = (word(lo + 15) << 32) | word(lo + 14);
                    let tex_lines = (word(lo + 17) << 32) | word(lo + 16);
                    if work > 0 || invocations > 0 {
                        eprintln!(
                            "tally frame {frame} {} {work} {invocations} {stream} {mem_bytes} {tex_ops} {atomic_ops} {lines_64} {lines_128} {tex_lines}",
                            p.name
                        );
                        frame_rows.push(TallyRow {
                            pipeline: p.name.to_string(),
                            work,
                            invocations,
                            stream,
                            mem_bytes,
                            tex_ops,
                            atomic_ops,
                            lines_64,
                            lines_128,
                            tex_lines,
                            transient_render: false,
                        });
                    }
                }
                if frame_rows.len() >= 4 || self.last_tallies.is_empty() {
                    self.last_tallies = frame_rows;
                }
                // Each indirect draw's vertices (an indexed draw's indices) and instances.
                for (k, (pipeline, label, _)) in drawn.iter().enumerate() {
                    let at = f.tally as usize + DRAWN_WORDS as usize * k;
                    let name = self.pipelines.get(*pipeline as usize).map_or("?", |p| &p.name);
                    eprintln!("drawn frame {frame} {label} {name} {} {}", word(at), word(at + 1));
                }
            }
            if code != 0 && found.is_none() {
                found = Some((code, frame));
            }
        }
        let Some((code, frame)) = found else { return Ok(()) };
        let fuel = code & IR_FUEL_BIT != 0;
        let number = code & !IR_FUEL_BIT;
        let (name, label) = match self.pipelines.get(number as usize - 1) {
            Some(p) => (
                format!("`{}`", p.name),
                f.labels.get(&(number - 1)).map(|l| format!(" (its pass or dispatch `{l}`)")),
            ),
            None => (format!("number {number}"), None),
        };
        let label = label.unwrap_or_default();
        if fuel {
            let most = wrela_abi::Target::HERE.limits().lane_fuel();
            return Err(Error::Gpu(format!(
                "pipeline {name}{label} ran out of fuel by frame {frame}: a lane did more than \
                 {most} work, what one does in the line's 50 ms at the GPU's warm clock \
                 (AGENTS.md, rule 2). Its loops stopped there, so what it drew or wrote is not \
                 whole. The run stops here. Bound its loops (a count the compiler can see), or \
                 cut its work over frames"
            )));
        }
        Err(Error::Gpu(format!(
            "debug build: pipeline {name} indexed an array out of range (by frame {frame}){label}; \
             the shader then reads or writes an element in range, or a zero"
        )))
    }
}
