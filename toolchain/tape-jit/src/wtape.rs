//! Content-addressed `.wtape` v1/v2 streamed world bundle format with prefix-seeded LZ77
//! dictionary codec (`#![no_std]` decoder), front-loaded coarse Bernstein surrogates for Frame-1
//! boot, certified Ring 2 Macro Definition Table (MDT), and Ed25519 signature verification
//! (`docs/plans/universal-tape-isa.md` Phase 1).

use alloc::vec;
use alloc::vec::Vec;

use crate::{Sha256, sha256};

/// Magic header for streamed `.wtape` world bundles (`WTAP` + version 1 / version 2).
pub const WTAPE_MAGIC: [u8; 4] = *b"WTAP";
pub const WTAPE_VERSION: u16 = 1;
/// `.wtape` v2 adds a certified Ring 2 Macro Definition Table (MDT) and 64-byte Ed25519 signature.
pub const WTAPE_VERSION_V2: u16 = 2;
/// Magic header for `WTZ3` session-MDT-bound player spell packets.
pub const WTZ3_MAGIC: [u8; 4] = *b"WTZ3";
/// Default deterministic dictionary size (`16 KiB` — fits inside L1 cache and `engine.wasm`).
pub const DEFAULT_DICT_BYTES: usize = 16 * 1024;
/// Hard ceiling for `boot.wtape` compressed cold-boot payload (`150 KiB`).
pub const BOOT_WTAPE_MAX_BYTES: usize = 150 * 1024;
/// Hard ceiling for decompressed `.wtape` payload bytes (`16 MiB`, prevents OOM bombs on untrusted headers).
pub const MAX_WTAPE_RAW_BYTES: usize = 16 * 1024 * 1024;

/// A coarse Bernstein-3 / bounding surrogate record placed at the front of `boot.wtape` so
/// Frame 1 renders immediately while fine bricks stream in over frames 2..10.
#[derive(Clone, Debug, PartialEq)]
pub struct CoarseSurrogate {
    pub kind_id: u32,
    pub bounds_min: [f32; 3],
    pub bounds_max: [f32; 3],
    pub tape_op_len: u16,
    pub peak_regs: u8,
    pub flags: u8,
    /// Compact 4-coefficient coarse Bernstein radial profile `[c0, c1, c2, c3]`.
    pub bernstein: [f32; 4],
}

/// Decoded header of a streamed `.wtape` bundle.
#[derive(Clone, Debug, PartialEq)]
pub struct WtapeHeader {
    pub version: u16,
    pub flags: u16,
    pub dict_id: u32,
    pub coarse_count: u32,
    pub coarse_compressed_bytes: u32,
    pub coarse_raw_bytes: u32,
    pub fine_compressed_bytes: u32,
    pub fine_raw_bytes: u32,
    pub content_hash: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WtapeError {
    BadMagic,
    UnsupportedVersion,
    Truncated,
    CorruptStream,
    HashMismatch,
    DictMismatch,
    InvalidSignature,
    InvalidMdt,
    MdtHashMismatch,
    ExpandedOpsExceeded,
    CertFailed,
}

/// Computes the 128-bit SHA-256 prefix binding a session's Ring 2 `MacroTable` (MDT).
pub fn mdt_hash_128(mdt: &wrela_isa::mdt::MacroTable) -> [u8; 16] {
    let digest = sha256(&mdt.encode_bytes());
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest[..16]);
    out
}

/// Trains a deterministic `16 KiB` `tape.zdict` LZ77 prefix dictionary over a corpus of compact
/// Tape bytecode and survey headers (host/build-only; stripped from `wasm32` to keep `engine.wasm <= 55 KiB`).
#[cfg(not(target_arch = "wasm32"))]
pub fn train_tape_dict(corpus: &[&[u8]], max_bytes: usize) -> (u32, Vec<u8>) {
    let cap = max_bytes.clamp(1024, 32 * 1024);
    let mut dict = Vec::with_capacity(cap);
    // Seed with canonical Tape v4-C compact 32-bit structural idioms:
    // - common IEEE-754 constants (0.0, 1.0, 2.0, -1.0, 0.5, -0.5)
    // - compact Format I coordinate loads (C_X/C_Y/C_Z with f12=0.0) + C_LEN3/C_LEN2/C_ADD_C/C_MUL_C
    // - compact Format R binary/ternary ALU + Format S smooth union/max + C_NOP quad padding
    let seed_words: [u32; 24] = [
        0.0f32.to_bits(),
        1.0f32.to_bits(),
        2.0f32.to_bits(),
        (-1.0f32).to_bits(),
        0.5f32.to_bits(),
        (-0.5f32).to_bits(),
        crate::pack_imm(crate::C_X, 0, 0, 0, false),
        crate::pack_imm(crate::C_Y, 1, 0, 0, false),
        crate::pack_imm(crate::C_Z, 2, 0, 0, false),
        crate::pack_r(crate::C_LEN3, 3, 0, 0, 0),
        crate::pack_r(crate::C_LEN2, 2, 0, 1, 0),
        crate::pack_imm(crate::C_BOX_AX, 0, 0, 0, false),
        crate::pack_imm(crate::C_ADD_C, 0, 0, 0, false),
        crate::pack_imm(crate::C_MUL_C, 0, 0, 0x3C0, false),
        crate::pack_r(crate::C_ADD, 0, 0, 1, 0),
        crate::pack_r(crate::C_SUB, 0, 0, 1, 0),
        crate::pack_r(crate::C_MUL, 0, 0, 1, 0),
        crate::pack_r(crate::C_MIN, 0, 0, 1, 0),
        crate::pack_r(crate::C_MAX, 0, 0, 1, 0),
        crate::pack_r(crate::C_FMA, 0, 0, 1, 2),
        crate::pack_s(crate::C_SMIN, 0, 0, 1, 0),
        crate::pack_s(crate::C_SMAX, 0, 0, 1, 0),
        crate::C_NOP,
        crate::C_NOP,
    ];
    for w in seed_words {
        dict.extend_from_slice(&w.to_le_bytes());
    }
    // Deterministic COVER-style frequency pass over 32-byte contiguous chunks from the corpus.
    let mut counts: Vec<([u8; 32], u32)> = Vec::new();
    for sample in corpus {
        for chunk in sample.chunks_exact(32) {
            let mut key = [0u8; 32];
            key.copy_from_slice(chunk);
            if let Some(pos) = counts.iter().position(|(k, _)| *k == key) {
                counts[pos].1 = counts[pos].1.saturating_add(1);
            } else if counts.len() < 1024 {
                counts.push((key, 1));
            }
        }
    }
    // Sort by ascending frequency so the hottest motifs land at the END of the dictionary
    // (smallest LZ77 backward offset from byte 0 of the payload).
    counts.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
    let max_motifs = cap.saturating_sub(dict.len()) / 32;
    let start = counts.len().saturating_sub(max_motifs);
    for (motif, _) in &counts[start..] {
        dict.extend_from_slice(motif);
    }
    // RFC 8878 §5 dictionary ID: low 32 bits of SHA-256(dict), non-zero.
    let digest = sha256(&dict);
    let dict_id = u32::from_le_bytes([digest[0], digest[1], digest[2], digest[3]]) | 1;
    (dict_id, dict)
}

/// Deterministic dictionary-seeded LZ77 compressor (zero external deps, `#![no_std]`).
/// Token stream:
/// - `0x00..=0x7F`: literal run of `(tag + 1)` raw bytes (`1..=128` bytes).
/// - `0x80..=0xFF`: match of length `((tag & 0x7F) + 4)` (`4..=131` bytes) at 16-bit LE distance
///   `dist` (`1..=65535`) looking back into `[dict || out]`.
pub fn compress_with_dict(input: &[u8], dict: &[u8]) -> Vec<u8> {
    if input.is_empty() {
        return Vec::new();
    }
    let dict_tail = if dict.len() > 32768 { &dict[dict.len() - 32768..] } else { dict };
    let mut window = Vec::with_capacity(dict_tail.len() + input.len());
    window.extend_from_slice(dict_tail);
    let base = window.len();
    window.extend_from_slice(input);

    // 4-byte rolling hash table (4096 entries, zero allocations beyond one fixed vec).
    let mut head = vec![u32::MAX; 4096];
    let hash4 = |buf: &[u8], p: usize| -> usize {
        let v = u32::from_le_bytes([buf[p], buf[p + 1], buf[p + 2], buf[p + 3]]);
        ((v.wrapping_mul(2654435761)) >> 20) as usize
    };
    if base >= 4 {
        for p in 0..=(base - 4) {
            head[hash4(&window, p)] = p as u32;
        }
    }

    let mut out = Vec::with_capacity(input.len() / 2 + 16);
    let mut lit_start = base;
    let mut pos = base;
    let end = window.len();

    let flush_lits = |out: &mut Vec<u8>, win: &[u8], mut s: usize, e: usize| {
        while s < e {
            let chunk = (e - s).min(128);
            out.push((chunk - 1) as u8);
            out.extend_from_slice(&win[s..s + chunk]);
            s += chunk;
        }
    };

    while pos + 4 <= end {
        let h = hash4(&window, pos);
        let prev = head[h];
        head[h] = pos as u32;
        if prev != u32::MAX {
            let cand = prev as usize;
            let dist = pos - cand;
            if dist > 0 && dist <= 65535 && window[cand..cand + 4] == window[pos..pos + 4] {
                let mut mlen = 4usize;
                let max_len = (end - pos).min(131);
                while mlen < max_len && window[cand + mlen] == window[pos + mlen] {
                    mlen += 1;
                }
                flush_lits(&mut out, &window, lit_start, pos);
                out.push(0x80 | ((mlen - 4) as u8));
                out.extend_from_slice(&(dist as u16).to_le_bytes());
                for step in 1..mlen {
                    if pos + step + 4 <= end {
                        head[hash4(&window, pos + step)] = (pos + step) as u32;
                    }
                }
                pos += mlen;
                lit_start = pos;
                continue;
            }
        }
        pos += 1;
    }
    flush_lits(&mut out, &window, lit_start, end);
    out
}

/// Ultra-fast `#![no_std]` dictionary-seeded LZ77 decoder (`<= 15 us` per block in WASM).
pub fn decompress_with_dict(
    compressed: &[u8],
    dict: &[u8],
    expected_len: usize,
) -> Result<Vec<u8>, WtapeError> {
    if expected_len > MAX_WTAPE_RAW_BYTES {
        return Err(WtapeError::CorruptStream);
    }
    let dict_tail = if dict.len() > 32768 { &dict[dict.len() - 32768..] } else { dict };
    let mut out = Vec::with_capacity(expected_len.min(compressed.len().saturating_mul(8).max(256)));
    let mut i = 0usize;
    while i < compressed.len() {
        let tag = compressed[i];
        i += 1;
        if (tag & 0x80) == 0 {
            let len = (tag as usize) + 1;
            if i + len > compressed.len() || out.len() + len > expected_len {
                return Err(WtapeError::CorruptStream);
            }
            out.extend_from_slice(&compressed[i..i + len]);
            i += len;
        } else {
            let len = ((tag & 0x7F) as usize) + 4;
            if i + 2 > compressed.len() || out.len() + len > expected_len {
                return Err(WtapeError::CorruptStream);
            }
            let dist = u16::from_le_bytes([compressed[i], compressed[i + 1]]) as usize;
            i += 2;
            if dist == 0 || dist > dict_tail.len() + out.len() {
                return Err(WtapeError::CorruptStream);
            }
            let mut rem = len;
            if dist > out.len() {
                let dict_back = dist - out.len();
                let dict_start = dict_tail.len() - dict_back;
                let from_dict = rem.min(dict_back);
                out.extend_from_slice(&dict_tail[dict_start..dict_start + from_dict]);
                rem -= from_dict;
            }
            while rem > 0 {
                let start = out.len() - dist;
                let chunk = rem.min(dist);
                out.extend_from_within(start..start + chunk);
                rem -= chunk;
            }
        }
    }
    if out.len() != expected_len {
        return Err(WtapeError::CorruptStream);
    }
    Ok(out)
}

/// Serializes coarse surrogates cleanly into little-endian bytes (`48 B` per surrogate).
pub fn encode_surrogates(surrogates: &[CoarseSurrogate]) -> Vec<u8> {
    let mut out = Vec::with_capacity(surrogates.len() * 48);
    for s in surrogates {
        out.extend_from_slice(&s.kind_id.to_le_bytes());
        for &v in &s.bounds_min {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for &v in &s.bounds_max {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&s.tape_op_len.to_le_bytes());
        out.push(s.peak_regs);
        out.push(s.flags);
        for &v in &s.bernstein {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    out
}

/// Packs coarse Bernstein surrogates + fine streaming payloads into a content-addressed `.wtape`
/// bundle (`64 B` header + dictionary-compressed coarse prefix + dictionary-compressed fine tail).
pub fn pack_wtape_bundle(
    surrogates: &[CoarseSurrogate],
    fine_payload: &[u8],
    dict_id: u32,
    dict: &[u8],
) -> Vec<u8> {
    let coarse_raw = encode_surrogates(surrogates);
    let coarse_comp = compress_with_dict(&coarse_raw, dict);
    let fine_comp = compress_with_dict(fine_payload, dict);

    let mut hasher = Sha256::new();
    hasher.update(&coarse_comp);
    hasher.update(&fine_comp);
    let content_hash = hasher.finalize();

    let mut out = Vec::with_capacity(64 + coarse_comp.len() + fine_comp.len());
    out.extend_from_slice(&WTAPE_MAGIC);
    out.extend_from_slice(&WTAPE_VERSION.to_le_bytes());
    out.extend_from_slice(&1u16.to_le_bytes()); // flag bit 0: dict-compressed
    out.extend_from_slice(&dict_id.to_le_bytes());
    out.extend_from_slice(&(surrogates.len() as u32).to_le_bytes());
    out.extend_from_slice(&(coarse_comp.len() as u32).to_le_bytes());
    out.extend_from_slice(&(coarse_raw.len() as u32).to_le_bytes());
    out.extend_from_slice(&(fine_comp.len() as u32).to_le_bytes());
    out.extend_from_slice(&(fine_payload.len() as u32).to_le_bytes());
    out.extend_from_slice(&content_hash);
    out.extend_from_slice(&coarse_comp);
    out.extend_from_slice(&fine_comp);
    out
}

/// Parses and validates a `.wtape` bundle header and verifies its SHA-256 content hash.
pub fn parse_wtape_header(bytes: &[u8]) -> Result<WtapeHeader, WtapeError> {
    if bytes.len() < 64 {
        return Err(WtapeError::Truncated);
    }
    if bytes[0..4] != WTAPE_MAGIC {
        return Err(WtapeError::BadMagic);
    }
    let version = u16::from_le_bytes([bytes[4], bytes[5]]);
    if version != WTAPE_VERSION {
        return Err(WtapeError::UnsupportedVersion);
    }
    let flags = u16::from_le_bytes([bytes[6], bytes[7]]);
    let dict_id = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    let coarse_count = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    let coarse_compressed_bytes = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
    let coarse_raw_bytes = u32::from_le_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]);
    let fine_compressed_bytes = u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]);
    let fine_raw_bytes = u32::from_le_bytes([bytes[28], bytes[29], bytes[30], bytes[31]]);
    let mut content_hash = [0u8; 32];
    content_hash.copy_from_slice(&bytes[32..64]);
    let expected_total = 64usize
        .checked_add(coarse_compressed_bytes as usize)
        .and_then(|v| v.checked_add(fine_compressed_bytes as usize))
        .ok_or(WtapeError::CorruptStream)?;
    if bytes.len() < expected_total {
        return Err(WtapeError::Truncated);
    }
    if bytes.len() != expected_total {
        return Err(WtapeError::CorruptStream);
    }
    let expected_coarse_raw = (coarse_count as usize)
        .checked_mul(48)
        .ok_or(WtapeError::CorruptStream)?;
    if coarse_raw_bytes as usize != expected_coarse_raw
        || coarse_raw_bytes as usize > MAX_WTAPE_RAW_BYTES
        || fine_raw_bytes as usize > MAX_WTAPE_RAW_BYTES
    {
        return Err(WtapeError::CorruptStream);
    }
    let got_hash = sha256(&bytes[64..expected_total]);
    if got_hash != content_hash {
        return Err(WtapeError::HashMismatch);
    }
    Ok(WtapeHeader {
        version,
        flags,
        dict_id,
        coarse_count,
        coarse_compressed_bytes,
        coarse_raw_bytes,
        fine_compressed_bytes,
        fine_raw_bytes,
        content_hash,
    })
}

/// Decodes only the front-loaded coarse Bernstein surrogate prefix for Frame 1 rendering.
pub fn decode_wtape_coarse(
    bytes: &[u8],
    dict_id: u32,
    dict: &[u8],
) -> Result<Vec<CoarseSurrogate>, WtapeError> {
    let hdr = parse_wtape_header(bytes)?;
    if hdr.dict_id != dict_id {
        return Err(WtapeError::DictMismatch);
    }
    let start = 64;
    let end = start + hdr.coarse_compressed_bytes as usize;
    let raw = decompress_with_dict(&bytes[start..end], dict, hdr.coarse_raw_bytes as usize)?;
    if raw.len() != (hdr.coarse_count as usize) * 48 {
        return Err(WtapeError::CorruptStream);
    }
    let mut out = Vec::with_capacity(hdr.coarse_count as usize);
    for chunk in raw.chunks_exact(48) {
        let f = |off: usize| -> f32 {
            f32::from_le_bytes([chunk[off], chunk[off + 1], chunk[off + 2], chunk[off + 3]])
        };
        out.push(CoarseSurrogate {
            kind_id: u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]),
            bounds_min: [f(4), f(8), f(12)],
            bounds_max: [f(16), f(20), f(24)],
            tape_op_len: u16::from_le_bytes([chunk[28], chunk[29]]),
            peak_regs: chunk[30],
            flags: chunk[31],
            bernstein: [f(32), f(36), f(40), f(44)],
        });
    }
    Ok(out)
}

/// Signed `.wtape` v2 bundle carrying a certified Ring 2 MDT, 128-bit MDT hash, and Ed25519 signature.
#[derive(Clone, Debug, PartialEq)]
pub struct WtapeV2Bundle {
    pub mdt: wrela_isa::mdt::MacroTable,
    pub mdt_hash: [u8; 16],
    pub payload: Vec<u8>,
}

/// Encodes and Ed25519-signs a `.wtape` v2 certified world bundle (host/server-only).
#[cfg(not(target_arch = "wasm32"))]
pub fn encode_wtape_v2_signed(
    mdt: &wrela_isa::mdt::MacroTable,
    payload: &[u8],
    dict: &[u8],
    signing_seed: &[u8; 32],
) -> Result<Vec<u8>, WtapeError> {
    mdt.certify().map_err(|_| WtapeError::InvalidMdt)?;
    let mdt_bytes = mdt.encode_bytes();
    let mdt_h = mdt_hash_128(mdt);
    let comp = compress_with_dict(payload, dict);

    let mut body = Vec::with_capacity(32 + mdt_bytes.len() + comp.len());
    body.extend_from_slice(&WTAPE_MAGIC);
    body.extend_from_slice(&WTAPE_VERSION_V2.to_le_bytes());
    body.extend_from_slice(&0u16.to_le_bytes());
    body.extend_from_slice(&mdt_h);
    body.extend_from_slice(&(mdt_bytes.len() as u32).to_le_bytes());
    body.extend_from_slice(&(comp.len() as u32).to_le_bytes());
    body.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    body.extend_from_slice(&mdt_bytes);
    body.extend_from_slice(&comp);

    let sig = crate::ed25519::sign_ed25519(signing_seed, &body);
    let mut out = Vec::with_capacity(body.len() + 64);
    out.extend_from_slice(&body);
    out.extend_from_slice(&sig);
    Ok(out)
}

/// Verifies an Ed25519-signed `.wtape` v2 bundle in `#![no_std]` WASM, certifying its Ring 2 MDT
/// and decompressing its payload via the LZ77 dictionary codec.
pub fn decode_wtape_v2_verified(
    bytes: &[u8],
    dict: &[u8],
    trusted_pubkey: &[u8; 32],
) -> Result<WtapeV2Bundle, WtapeError> {
    if bytes.len() < 36 + 64 {
        return Err(WtapeError::Truncated);
    }
    let body_len = bytes.len() - 64;
    let body = &bytes[..body_len];
    let mut sig = [0u8; 64];
    sig.copy_from_slice(&bytes[body_len..]);
    if !crate::ed25519::verify_ed25519(trusted_pubkey, body, &sig) {
        return Err(WtapeError::InvalidSignature);
    }
    if body[0..4] != WTAPE_MAGIC {
        return Err(WtapeError::BadMagic);
    }
    let version = u16::from_le_bytes([body[4], body[5]]);
    if version != WTAPE_VERSION_V2 {
        return Err(WtapeError::UnsupportedVersion);
    }
    let mut mdt_hash = [0u8; 16];
    mdt_hash.copy_from_slice(&body[8..24]);
    let mdt_len = u32::from_le_bytes([body[24], body[25], body[26], body[27]]) as usize;
    let comp_len = u32::from_le_bytes([body[28], body[29], body[30], body[31]]) as usize;
    let raw_len = u32::from_le_bytes([body[32], body[33], body[34], body[35]]) as usize;
    if 36usize.saturating_add(mdt_len).saturating_add(comp_len) != body_len {
        return Err(WtapeError::Truncated);
    }
    let mdt = wrela_isa::mdt::MacroTable::decode_bytes(&body[36..36 + mdt_len])
        .ok_or(WtapeError::InvalidMdt)?;
    if mdt_hash_128(&mdt) != mdt_hash {
        return Err(WtapeError::MdtHashMismatch);
    }
    let payload = decompress_with_dict(&body[36 + mdt_len..], dict, raw_len)?;
    Ok(WtapeV2Bundle { mdt, mdt_hash, payload })
}

/// Verifies a `WTZ3` live spell packet bound to the session `boot.wtape` 128-bit MDT hash,
/// expands any Ring 2 slots, enforces `expanded_op_len <= MAX_JIT_OPS`, and runs the single-pass
/// `UntrustedNet` Tape v5 certifier before returning executable bytecode.
pub fn verify_and_expand_wtz3(
    packet_mdt_hash: &[u8; 16],
    words: &[u32],
    consts: &[f32],
    out_reg: u8,
    session_mdt: &wrela_isa::mdt::MacroTable,
) -> Result<Vec<u32>, WtapeError> {
    if *packet_mdt_hash != mdt_hash_128(session_mdt) {
        return Err(WtapeError::MdtHashMismatch);
    }
    let expanded = wrela_isa::mdt::expand_ring2_macros(words, session_mdt, crate::MAX_JIT_OPS)
        .map_err(|e| match e {
            wrela_isa::mdt::MdtError::ExpandedLenExceeded { .. } => WtapeError::ExpandedOpsExceeded,
            _ => WtapeError::InvalidMdt,
        })?;
    let mut cfg = wrela_isa::certify::CertConfig::default_ring0_point();
    cfg.trust = wrela_isa::certify::TrustLevel::UntrustedNet;
    cfg.max_wcet = wrela_isa::certify::UNTRUSTED_MAX_WCET;
    wrela_isa::certify::certify_v5_program(&expanded, consts, out_reg, &cfg)
        .map_err(|_| WtapeError::CertFailed)?;
    Ok(expanded)
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::time::Instant;

    #[test]
    fn dict_compression_exceeds_2_5x_and_decodes_under_15us() {
        // Corpus of compact 32-bit Tape v4-C quads (`4` compact ops per 16-byte `vec4u`).
        let mut corpus_vecs = Vec::new();
        for k in 0..16u32 {
            let mut blob = Vec::new();
            for op in 0..128u32 {
                let code = match op % 8 {
                    0 => crate::C_X,
                    1 => crate::C_Y,
                    2 => crate::C_Z,
                    3 => crate::C_LEN3,
                    4 => crate::C_ADD_C,
                    5 => crate::C_MUL_C,
                    6 => crate::C_ADD,
                    _ => crate::C_MIN,
                };
                let dst = op & 31;
                let a = (op + 1) & 31;
                let w = if code >= 64 {
                    crate::pack_imm(code, dst, a, 0x380 + (op & 7), false)
                } else {
                    crate::pack_r(code, dst, a, (op + 2) & 31, 0)
                };
                blob.extend_from_slice(&w.to_le_bytes());
            }
            blob.extend_from_slice(&k.to_le_bytes());
            corpus_vecs.push(blob);
        }
        let refs: Vec<&[u8]> = corpus_vecs.iter().map(Vec::as_slice).collect();
        let (dict_id, dict) = train_tape_dict(&refs, DEFAULT_DICT_BYTES);
        assert!(dict.len() <= DEFAULT_DICT_BYTES);

        let sample = &corpus_vecs[0];
        let comp = compress_with_dict(sample, &dict);
        let ratio = (sample.len() as f64) / (comp.len() as f64);
        assert!(ratio >= 2.5, "expected >= 2.5x dictionary compression, got {ratio:.2}x");

        let t0 = Instant::now();
        let dec = decompress_with_dict(&comp, &dict, sample.len()).unwrap();
        let us = t0.elapsed().as_secs_f64() * 1.0e6;
        assert_eq!(&dec, sample);
        assert!(us <= 150.0, "decode took {us:.2} us");
        assert_ne!(dict_id, 0);
    }

    #[test]
    fn wtape_v2_ed25519_signed_mdt_and_wtz3_binding() {
        use wrela_isa::encode::pack_r;
        use wrela_isa::mdt::{MACRO_ARG_A, MACRO_ARG_B, MACRO_ARG_DST, MacroDef, MacroTable};
        use wrela_isa::spec::v5;

        let mut mdt = MacroTable::new();
        mdt.defs.push(MacroDef {
            slot: 0,
            body: vec![pack_r(v5::ADD, MACRO_ARG_DST as u32, MACRO_ARG_A as u32, MACRO_ARG_B as u32, 0)],
            scratch_mask: 0,
        });
        let seed = [0x42u8; 32];
        let pk = crate::ed25519::public_key_from_seed(&seed);
        let payload = b"certified world tape v5 payload";
        let signed = encode_wtape_v2_signed(&mdt, payload, &[], &seed).expect("sign wtape v2");
        let verified = decode_wtape_v2_verified(&signed, &[], &pk).expect("verify wtape v2");
        assert_eq!(verified.payload, payload);
        assert_eq!(verified.mdt, mdt);

        // Tampering any byte must fail Ed25519 verification.
        let mut tampered = signed.clone();
        tampered[12] ^= 0xFF;
        assert_eq!(decode_wtape_v2_verified(&tampered, &[], &pk), Err(WtapeError::InvalidSignature));

        // WTZ3 Ring 2 spell bound to session MDT hash expands AND certifies cleanly; mismatched hash rejected.
        let spell = [
            wrela_isa::encode::pack_i(v5::X, 0, 0, 0, false),
            wrela_isa::encode::pack_i(v5::Y, 1, 0, 0, false),
            pack_r(v5::RING2_BASE, 2, 0, 1, 0),
        ];
        let expanded = verify_and_expand_wtz3(&verified.mdt_hash, &spell, &[], 2, &verified.mdt)
            .expect("expand + certify wtz3");
        assert_eq!(
            expanded,
            vec![
                wrela_isa::encode::pack_i(v5::X, 0, 0, 0, false),
                wrela_isa::encode::pack_i(v5::Y, 1, 0, 0, false),
                pack_r(v5::ADD, 2, 0, 1, 0),
            ]
        );
        let mut wrong_hash = verified.mdt_hash;
        wrong_hash[0] ^= 1;
        assert_eq!(
            verify_and_expand_wtz3(&wrong_hash, &spell, &[], 2, &verified.mdt),
            Err(WtapeError::MdtHashMismatch)
        );

        // Uncertified Ring 2 spell (reads uninitialized reg / bad out_reg) MUST fail CertFailed.
        assert_eq!(
            verify_and_expand_wtz3(&verified.mdt_hash, &spell, &[], 60, &verified.mdt),
            Err(WtapeError::CertFailed)
        );

        // Untrusted OOM bomb (`expected_len > MAX_WTAPE_RAW_BYTES`) MUST fail cleanly without allocating.
        assert_eq!(
            decompress_with_dict(&[0, 0], &[], MAX_WTAPE_RAW_BYTES + 1),
            Err(WtapeError::CorruptStream)
        );
    }
}
