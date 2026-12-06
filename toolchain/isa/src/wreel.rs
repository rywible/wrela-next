//! `.wreel` Binary Bundle Container (`docs/plans/tape-native-architecture.md` §5.1.1).
//!
//! Layout (`#![no_std]` compatible):
//! - `HEADER` (`64` bytes): magic `"WREL"`, version `1`, `flux_cap_mask`, `phase_cap_mask`,
//!   `sha256` payload digest (covers all sections after header+sig), section byte lengths
//!   (`FLUX`, `PHASE`, `MDT`, `CONTENT_TABLE`, `DATA`, `EXPORTS`), and standard entry IDs
//!   (`init`, `tick`, `render`, `audio_init`).
//! - `SIGNATURE` (`64` bytes): Ed25519 signature over the `64`-byte header (verified in `toolchain/deck/`).
//! - Sections in deterministic order: `FLUX | PHASE | MDT | CONTENT_TABLE | DATA | EXPORTS`.

use alloc::string::String;
use alloc::vec::Vec;

pub const WREEL_MAGIC: [u8; 4] = *b"WREL";
pub const WREEL_VERSION: u32 = 1;
pub const WREEL_HEADER_BYTES: usize = 64;
pub const WREEL_SIG_BYTES: usize = 64;
pub const WREEL_PREFIX_BYTES: usize = WREEL_HEADER_BYTES + WREEL_SIG_BYTES;
pub const ENTRY_NONE: u16 = 0xFFFF;
/// Domain separation tag for Ed25519 signing/verification over `domain(8) || header(64) || sha256(payload)(32)`.
pub const WREEL_SIGN_DOMAIN: [u8; 8] = *b"WRELv1\0\0";
pub const WREEL_SIGN_MSG_BYTES: usize = 8 + WREEL_HEADER_BYTES + 32;

/// Canonical decoded `FLUX` function record stored inside `WreelBundle::flux_section`.
/// Wire layout: `[out_reg: u8, peak_regs: u8, tier: u8, flags: u8, word_len: u32, const_len: u32, words..., consts...]`.
#[derive(Clone, Debug, PartialEq)]
pub struct FluxRecord {
    pub out_reg: u8,
    pub peak_regs: u8,
    pub tier: u8,
    pub flags: u8,
    pub words: Vec<u32>,
    pub consts: Vec<f32>,
}

impl FluxRecord {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + self.words.len() * 4 + self.consts.len() * 4);
        out.push(self.out_reg);
        out.push(self.peak_regs);
        out.push(self.tier);
        out.push(self.flags);
        out.extend_from_slice(&(self.words.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.consts.len() as u32).to_le_bytes());
        for &w in &self.words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for &c in &self.consts {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WreelError> {
        if bytes.len() < 12 {
            return Err(WreelError::MalformedSection);
        }
        let out_reg = bytes[0];
        let peak_regs = bytes[1];
        let tier = bytes[2];
        let flags = bytes[3];
        let word_len = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
        let const_len = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
        let words_bytes = word_len.checked_mul(4).ok_or(WreelError::MalformedSection)?;
        let consts_bytes = const_len.checked_mul(4).ok_or(WreelError::MalformedSection)?;
        let total = 12usize
            .checked_add(words_bytes)
            .and_then(|n| n.checked_add(consts_bytes))
            .ok_or(WreelError::MalformedSection)?;
        if bytes.len() != total {
            return Err(WreelError::MalformedSection);
        }
        let mut words = Vec::with_capacity(word_len);
        let mut off = 12usize;
        for _ in 0..word_len {
            words.push(u32::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
            ]));
            off += 4;
        }
        let mut consts = Vec::with_capacity(const_len);
        for _ in 0..const_len {
            consts.push(f32::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
            ]));
            off += 4;
        }
        Ok(Self { out_reg, peak_regs, tier, flags, words, consts })
    }
}

/// Canonical decoded `PHASE` function record stored inside `WreelBundle::phase_section`.
/// Wire layout: `[n_regs: u8, argc: u8, retc: u8, types_len: u8, cap_mask: u32, word_len: u32, pool_len: u32, types..., words..., pool...]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseRecord {
    pub header: crate::phase::PhaseFnHeader,
    pub words: Vec<u32>,
    pub pool: Vec<u128>,
}

impl PhaseRecord {
    pub fn encode(&self) -> Vec<u8> {
        let tbytes = crate::phase::pack_type_table(&self.header.reg_types);
        let mut out =
            Vec::with_capacity(16 + tbytes.len() + self.words.len() * 4 + self.pool.len() * 16);
        out.push(self.header.reg_types.len() as u8);
        out.push(self.header.argc);
        out.push(self.header.retc);
        out.push(tbytes.len() as u8);
        out.extend_from_slice(&self.header.cap_mask.0.to_le_bytes());
        out.extend_from_slice(&(self.words.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.pool.len() as u32).to_le_bytes());
        out.extend_from_slice(&tbytes);
        for &w in &self.words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for &v in &self.pool {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WreelError> {
        if bytes.len() < 16 {
            return Err(WreelError::MalformedSection);
        }
        let n_regs = bytes[0] as usize;
        let argc = bytes[1];
        let retc = bytes[2];
        let types_len = bytes[3] as usize;
        let cap_mask = crate::phase::PhaseCapBits(u32::from_le_bytes([
            bytes[4], bytes[5], bytes[6], bytes[7],
        ]));
        let word_len = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
        let pool_len = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]) as usize;
        let words_bytes = word_len.checked_mul(4).ok_or(WreelError::MalformedSection)?;
        let pool_bytes = pool_len.checked_mul(16).ok_or(WreelError::MalformedSection)?;
        let total = 16usize
            .checked_add(types_len)
            .and_then(|n| n.checked_add(words_bytes))
            .and_then(|n| n.checked_add(pool_bytes))
            .ok_or(WreelError::MalformedSection)?;
        if bytes.len() != total {
            return Err(WreelError::MalformedSection);
        }
        let reg_types = crate::phase::unpack_type_table(&bytes[16..16 + types_len], n_regs)
            .ok_or(WreelError::MalformedSection)?;
        let mut off = 16 + types_len;
        let mut words = Vec::with_capacity(word_len);
        for _ in 0..word_len {
            words.push(u32::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
            ]));
            off += 4;
        }
        let mut pool = Vec::with_capacity(pool_len);
        for _ in 0..pool_len {
            let mut b16 = [0u8; 16];
            b16.copy_from_slice(&bytes[off..off + 16]);
            pool.push(u128::from_le_bytes(b16));
            off += 16;
        }
        Ok(Self {
            header: crate::phase::PhaseFnHeader {
                reg_types,
                argc,
                retc,
                sim_bytes: 0,
                scratch_bytes: 0,
                cap_mask,
            },
            words,
            pool,
        })
    }
}

/// Computes the domain-separated 104-byte Ed25519 signing message over full 256-bit payload SHA-256:
/// `WREEL_SIGN_DOMAIN (8 B) || header (64 B) || sha256(payload) (32 B)`.
pub fn wreel_signing_message(bytes: &[u8]) -> Option<[u8; WREEL_SIGN_MSG_BYTES]> {
    if bytes.len() < WREEL_PREFIX_BYTES {
        return None;
    }
    let payload_sha = sha256(&bytes[WREEL_PREFIX_BYTES..]);
    let mut msg = [0u8; WREEL_SIGN_MSG_BYTES];
    msg[0..8].copy_from_slice(&WREEL_SIGN_DOMAIN);
    msg[8..8 + WREEL_HEADER_BYTES].copy_from_slice(&bytes[0..WREEL_HEADER_BYTES]);
    msg[8 + WREEL_HEADER_BYTES..].copy_from_slice(&payload_sha);
    Some(msg)
}

/// Content-table kind deduplicating shared `FLUX` subtapes and `PHASE` helpers by 128-bit digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ContentKind {
    FluxSubtape = 0,
    PhaseFunc = 1,
    DataBlob = 2,
}

impl ContentKind {
    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::FluxSubtape),
            1 => Some(Self::PhaseFunc),
            2 => Some(Self::DataBlob),
            _ => None,
        }
    }
}

/// One content-addressed entry in `CONTENT_TABLE` (`28` bytes encoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContentEntry {
    pub digest128: [u8; 16],
    pub kind: ContentKind,
    pub flags: u8,
    pub index: u16,
    pub byte_offset: u32,
    pub byte_len: u32,
}

/// Named export entry in `EXPORTS` (e.g., `init`, `tick`, `render`, `audio_init`, `test_*`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportEntry {
    pub name: String,
    pub kind: ContentKind,
    pub index: u16,
}

/// Decoded `.wreel` header (`64` bytes on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WreelHeader {
    pub version: u32,
    pub flux_cap_mask: u32,
    pub phase_cap_mask: u32,
    pub entry_init: u16,
    pub entry_tick: u16,
    pub entry_render: u16,
    pub entry_audio_init: u16,
    pub flux_len: u32,
    pub phase_len: u32,
    pub mdt_len: u32,
    pub content_table_len: u32,
    pub data_len: u32,
    pub exports_len: u32,
    /// First `16` bytes (`128` bits) of payload SHA-256 inside the 64-byte header (full 32-byte
    /// SHA-256 is hashed during Ed25519 signing/verification over `header || payload`).
    pub payload_digest128: [u8; 16],
}

/// Complete in-memory `.wreel` bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WreelBundle {
    pub flux_cap_mask: u32,
    pub phase_cap_mask: u32,
    pub entry_init: u16,
    pub entry_tick: u16,
    pub entry_render: u16,
    pub entry_audio_init: u16,
    pub flux_section: Vec<u8>,
    pub phase_section: Vec<u8>,
    pub mdt_section: Vec<u8>,
    pub content_table: Vec<ContentEntry>,
    pub data_section: Vec<u8>,
    pub exports: Vec<ExportEntry>,
    pub signature: [u8; WREEL_SIG_BYTES],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WreelError {
    Truncated,
    BadMagic,
    UnsupportedVersion(u32),
    LengthMismatch,
    DigestMismatch,
    MalformedContentTable,
    MalformedExports,
    MalformedSection,
}

/// Compact `#![no_std]` SHA-256 (FIPS 180-4) for `.wreel` payload & `CONTENT_TABLE` digests.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut blocks = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    blocks.extend_from_slice(data);
    blocks.push(0x80);
    while (blocks.len() % 64) != 56 {
        blocks.push(0);
    }
    blocks.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in blocks.chunks_exact(64) {
        for i in 0..16 {
            let o = i * 4;
            w[i] = u32::from_be_bytes([chunk[o], chunk[o + 1], chunk[o + 2], chunk[o + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        let add = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(add[i]);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[i * 4..i * 4 + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

/// Computes a 128-bit content digest for `CONTENT_TABLE` deduplication & `flux_jit` memoization.
pub fn content_digest128(kind: ContentKind, bytes: &[u8]) -> [u8; 16] {
    let mut buf = Vec::with_capacity(1 + bytes.len());
    buf.push(kind as u8);
    buf.extend_from_slice(bytes);
    let full = sha256(&buf);
    let mut d = [0u8; 16];
    d.copy_from_slice(&full[..16]);
    d
}

fn encode_content_table(entries: &[ContentEntry]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + entries.len() * 28);
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for e in entries {
        out.extend_from_slice(&e.digest128);
        out.push(e.kind as u8);
        out.push(e.flags);
        out.extend_from_slice(&e.index.to_le_bytes());
        out.extend_from_slice(&e.byte_offset.to_le_bytes());
        out.extend_from_slice(&e.byte_len.to_le_bytes());
    }
    out
}

fn decode_content_table(bytes: &[u8]) -> Result<Vec<ContentEntry>, WreelError> {
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    if bytes.len() < 4 {
        return Err(WreelError::MalformedContentTable);
    }
    let count = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize;
    let expected = count
        .checked_mul(28)
        .and_then(|n| n.checked_add(4))
        .ok_or(WreelError::MalformedContentTable)?;
    if bytes.len() != expected {
        return Err(WreelError::MalformedContentTable);
    }
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let o = 4 + i * 28;
        let mut digest128 = [0u8; 16];
        digest128.copy_from_slice(&bytes[o..o + 16]);
        let kind = ContentKind::from_u8(bytes[o + 16]).ok_or(WreelError::MalformedContentTable)?;
        let flags = bytes[o + 17];
        let index = u16::from_le_bytes([bytes[o + 18], bytes[o + 19]]);
        let byte_offset = u32::from_le_bytes([bytes[o + 20], bytes[o + 21], bytes[o + 22], bytes[o + 23]]);
        let byte_len = u32::from_le_bytes([bytes[o + 24], bytes[o + 25], bytes[o + 26], bytes[o + 27]]);
        out.push(ContentEntry { digest128, kind, flags, index, byte_offset, byte_len });
    }
    Ok(out)
}

fn encode_exports(exports: &[ExportEntry]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(exports.len() as u32).to_le_bytes());
    for e in exports {
        out.push(e.kind as u8);
        out.extend_from_slice(&e.index.to_le_bytes());
        let nb = e.name.as_bytes();
        out.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        out.extend_from_slice(nb);
    }
    out
}

fn decode_exports(bytes: &[u8]) -> Result<Vec<ExportEntry>, WreelError> {
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    if bytes.len() < 4 {
        return Err(WreelError::MalformedExports);
    }
    let count = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize;
    let max_possible = (bytes.len() - 4) / 5;
    if count > max_possible {
        return Err(WreelError::MalformedExports);
    }
    let mut off = 4usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        if off.checked_add(5).is_none_or(|end| end > bytes.len()) {
            return Err(WreelError::MalformedExports);
        }
        let kind = ContentKind::from_u8(bytes[off]).ok_or(WreelError::MalformedExports)?;
        let index = u16::from_le_bytes([bytes[off + 1], bytes[off + 2]]);
        let nlen = u16::from_le_bytes([bytes[off + 3], bytes[off + 4]]) as usize;
        off += 5;
        if off.checked_add(nlen).is_none_or(|end| end > bytes.len()) {
            return Err(WreelError::MalformedExports);
        }
        let name = core::str::from_utf8(&bytes[off..off + nlen])
            .map_err(|_| WreelError::MalformedExports)?;
        off += nlen;
        out.push(ExportEntry { name: String::from(name), kind, index });
    }
    if off != bytes.len() {
        return Err(WreelError::MalformedExports);
    }
    Ok(out)
}

impl WreelBundle {
    /// Creates an empty unsigned `.wreel` bundle ready to populate.
    pub fn new() -> Self {
        Self {
            flux_cap_mask: 0,
            phase_cap_mask: 0,
            entry_init: ENTRY_NONE,
            entry_tick: ENTRY_NONE,
            entry_render: ENTRY_NONE,
            entry_audio_init: ENTRY_NONE,
            flux_section: Vec::new(),
            phase_section: Vec::new(),
            mdt_section: Vec::new(),
            content_table: Vec::new(),
            data_section: Vec::new(),
            exports: Vec::new(),
            signature: [0u8; WREEL_SIG_BYTES],
        }
    }

    /// Encodes the bundle into canonical `.wreel` binary bytes (`64 B` header + `64 B` sig + sections).
    pub fn encode(&self) -> Vec<u8> {
        let ct_bytes = encode_content_table(&self.content_table);
        let exp_bytes = encode_exports(&self.exports);
        let payload_len = self.flux_section.len()
            + self.phase_section.len()
            + self.mdt_section.len()
            + ct_bytes.len()
            + self.data_section.len()
            + exp_bytes.len();
        let mut payload = Vec::with_capacity(payload_len);
        payload.extend_from_slice(&self.flux_section);
        payload.extend_from_slice(&self.phase_section);
        payload.extend_from_slice(&self.mdt_section);
        payload.extend_from_slice(&ct_bytes);
        payload.extend_from_slice(&self.data_section);
        payload.extend_from_slice(&exp_bytes);

        let digest = sha256(&payload);
        let mut header = [0u8; WREEL_HEADER_BYTES];
        header[0..4].copy_from_slice(&WREEL_MAGIC);
        header[4..8].copy_from_slice(&WREEL_VERSION.to_le_bytes());
        header[8..12].copy_from_slice(&self.flux_cap_mask.to_le_bytes());
        header[12..16].copy_from_slice(&self.phase_cap_mask.to_le_bytes());
        header[16..18].copy_from_slice(&self.entry_init.to_le_bytes());
        header[18..20].copy_from_slice(&self.entry_tick.to_le_bytes());
        header[20..22].copy_from_slice(&self.entry_render.to_le_bytes());
        header[22..24].copy_from_slice(&self.entry_audio_init.to_le_bytes());
        header[24..28].copy_from_slice(&(self.flux_section.len() as u32).to_le_bytes());
        header[28..32].copy_from_slice(&(self.phase_section.len() as u32).to_le_bytes());
        header[32..36].copy_from_slice(&(self.mdt_section.len() as u32).to_le_bytes());
        header[36..40].copy_from_slice(&(ct_bytes.len() as u32).to_le_bytes());
        header[40..44].copy_from_slice(&(self.data_section.len() as u32).to_le_bytes());
        header[44..48].copy_from_slice(&(exp_bytes.len() as u32).to_le_bytes());
        header[48..64].copy_from_slice(&digest[..16]);

        let mut out = Vec::with_capacity(WREEL_PREFIX_BYTES + payload.len());
        out.extend_from_slice(&header);
        out.extend_from_slice(&self.signature);
        out.extend_from_slice(&payload);
        out
    }

    /// Parses and validates header structure + SHA-256 payload digest of a `.wreel` byte slice.
    pub fn decode(bytes: &[u8]) -> Result<Self, WreelError> {
        let hdr = parse_wreel_header(bytes)?;
        let expected_payload = (hdr.flux_len as usize)
            .checked_add(hdr.phase_len as usize)
            .and_then(|n| n.checked_add(hdr.mdt_len as usize))
            .and_then(|n| n.checked_add(hdr.content_table_len as usize))
            .and_then(|n| n.checked_add(hdr.data_len as usize))
            .and_then(|n| n.checked_add(hdr.exports_len as usize))
            .ok_or(WreelError::LengthMismatch)?;
        let expected_total = WREEL_PREFIX_BYTES
            .checked_add(expected_payload)
            .ok_or(WreelError::LengthMismatch)?;
        if bytes.len() != expected_total {
            return Err(WreelError::LengthMismatch);
        }
        let payload = &bytes[WREEL_PREFIX_BYTES..];
        let digest = sha256(payload);
        if digest[..16] != hdr.payload_digest128 {
            return Err(WreelError::DigestMismatch);
        }
        let mut sig = [0u8; WREEL_SIG_BYTES];
        sig.copy_from_slice(&bytes[WREEL_HEADER_BYTES..WREEL_PREFIX_BYTES]);

        let mut off = 0usize;
        let take = |off: &mut usize, len: u32| -> &[u8] {
            let start = *off;
            *off += len as usize;
            &payload[start..*off]
        };
        let flux_section = take(&mut off, hdr.flux_len).to_vec();
        let phase_section = take(&mut off, hdr.phase_len).to_vec();
        let mdt_section = take(&mut off, hdr.mdt_len).to_vec();
        let ct_raw = take(&mut off, hdr.content_table_len);
        let data_section = take(&mut off, hdr.data_len).to_vec();
        let exp_raw = take(&mut off, hdr.exports_len);

        Ok(Self {
            flux_cap_mask: hdr.flux_cap_mask,
            phase_cap_mask: hdr.phase_cap_mask,
            entry_init: hdr.entry_init,
            entry_tick: hdr.entry_tick,
            entry_render: hdr.entry_render,
            entry_audio_init: hdr.entry_audio_init,
            flux_section,
            phase_section,
            mdt_section,
            content_table: decode_content_table(ct_raw)?,
            data_section,
            exports: decode_exports(exp_raw)?,
            signature: sig,
        })
    }

    /// Decodes a `FLUX` function record by content index from `flux_section` using `content_table`
    /// (or decodes the whole `flux_section` as a single record when `content_table` has no `FluxSubtape` entry).
    pub fn decode_flux_record(&self, index: u16) -> Result<FluxRecord, WreelError> {
        if let Some(ce) = self
            .content_table
            .iter()
            .find(|e| e.kind == ContentKind::FluxSubtape && e.index == index)
        {
            let start = ce.byte_offset as usize;
            let end = start.checked_add(ce.byte_len as usize).ok_or(WreelError::MalformedSection)?;
            let slice = self.flux_section.get(start..end).ok_or(WreelError::MalformedSection)?;
            return FluxRecord::decode(slice);
        }
        if index == 0 && !self.flux_section.is_empty() {
            return FluxRecord::decode(&self.flux_section);
        }
        Err(WreelError::MalformedSection)
    }

    /// Decodes a `PHASE` function record by content index from `phase_section` using `content_table`
    /// (or decodes the whole `phase_section` as a single record when `content_table` has no `PhaseFunc` entry).
    pub fn decode_phase_record(&self, index: u16) -> Result<PhaseRecord, WreelError> {
        if let Some(ce) = self
            .content_table
            .iter()
            .find(|e| e.kind == ContentKind::PhaseFunc && e.index == index)
        {
            let start = ce.byte_offset as usize;
            let end = start.checked_add(ce.byte_len as usize).ok_or(WreelError::MalformedSection)?;
            let slice = self.phase_section.get(start..end).ok_or(WreelError::MalformedSection)?;
            return PhaseRecord::decode(slice);
        }
        if index == 0 && !self.phase_section.is_empty() {
            return PhaseRecord::decode(&self.phase_section);
        }
        Err(WreelError::MalformedSection)
    }
}

impl Default for WreelBundle {
    fn default() -> Self {
        Self::new()
    }
}

/// Parses the `64`-byte `.wreel` header without allocating sections.
pub fn parse_wreel_header(bytes: &[u8]) -> Result<WreelHeader, WreelError> {
    if bytes.len() < WREEL_PREFIX_BYTES {
        return Err(WreelError::Truncated);
    }
    if bytes[0..4] != WREEL_MAGIC {
        return Err(WreelError::BadMagic);
    }
    let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    if version != WREEL_VERSION {
        return Err(WreelError::UnsupportedVersion(version));
    }
    let u32_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let u16_at = |o: usize| u16::from_le_bytes([bytes[o], bytes[o + 1]]);
    let mut payload_digest128 = [0u8; 16];
    payload_digest128.copy_from_slice(&bytes[48..64]);
    Ok(WreelHeader {
        version,
        flux_cap_mask: u32_at(8),
        phase_cap_mask: u32_at(12),
        entry_init: u16_at(16),
        entry_tick: u16_at(18),
        entry_render: u16_at(20),
        entry_audio_init: u16_at(22),
        flux_len: u32_at(24),
        phase_len: u32_at(28),
        mdt_len: u32_at(32),
        content_table_len: u32_at(36),
        data_len: u32_at(40),
        exports_len: u32_at(44),
        payload_digest128,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wreel_roundtrip_and_tamper_detection() {
        let mut b = WreelBundle::new();
        b.flux_cap_mask = 0x1F;
        b.phase_cap_mask = 0x3F;
        b.entry_init = 0;
        b.entry_tick = 1;
        b.entry_render = 2;
        b.flux_section = alloc::vec![1, 2, 3, 4, 5, 6, 7, 8];
        b.phase_section = alloc::vec![9, 10, 11, 12];
        b.data_section = alloc::vec![42, 43];
        b.content_table.push(ContentEntry {
            digest128: content_digest128(ContentKind::FluxSubtape, &b.flux_section),
            kind: ContentKind::FluxSubtape,
            flags: 0,
            index: 0,
            byte_offset: 0,
            byte_len: 8,
        });
        b.exports.push(ExportEntry {
            name: String::from("render"),
            kind: ContentKind::PhaseFunc,
            index: 2,
        });

        let encoded = b.encode();
        let decoded = WreelBundle::decode(&encoded).expect("decode wreel");
        assert_eq!(decoded, b);

        // Tampering any payload byte must fail SHA-256 integrity check.
        let mut bad = encoded.clone();
        let last = bad.len() - 1;
        bad[last] ^= 0xFF;
        assert_eq!(WreelBundle::decode(&bad), Err(WreelError::DigestMismatch));
    }
}
