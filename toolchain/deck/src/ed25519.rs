//! Compact `#![no_std]` RFC 8032 Ed25519 signature verifier (and host/test signer) for
//! `.wtape` v2 signed certified bundles (`docs/plans/universal-tape-isa.md` §4 Rule 8 & Phase 1).
//!
//! Zero external dependencies, zero heap allocations in `verify`, ~3 KiB compiled WASM.

use core::ops::{Add, Mul, Neg, Sub};

// ---- SHA-512 (FIPS 180-4) -----------------------------------------------------------------------

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

struct Sha512 {
    h: [u64; 8],
    buf: [u8; 128],
    buf_len: usize,
    total_len: u128,
}

impl Sha512 {
    fn new() -> Self {
        Self {
            h: [
                0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
            ],
            buf: [0; 128],
            buf_len: 0,
            total_len: 0,
        }
    }

    fn compress(h: &mut [u64; 8], block: &[u8; 128]) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            let j = i * 8;
            w[i] = u64::from_be_bytes([
                block[j], block[j + 1], block[j + 2], block[j + 3],
                block[j + 4], block[j + 5], block[j + 6], block[j + 7],
            ]);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..80 {
            let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA512_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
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
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u128;
        if self.buf_len > 0 {
            let take = (128 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 128 {
                let blk = self.buf;
                Self::compress(&mut self.h, &blk);
                self.buf_len = 0;
            }
        }
        while data.len() >= 128 {
            let mut blk = [0u8; 128];
            blk.copy_from_slice(&data[..128]);
            Self::compress(&mut self.h, &blk);
            data = &data[128..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self) -> [u8; 64] {
        let bit_len = self.total_len * 8;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 112 {
            for b in &mut self.buf[self.buf_len..128] {
                *b = 0;
            }
            let blk = self.buf;
            Self::compress(&mut self.h, &blk);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..112] {
            *b = 0;
        }
        self.buf[112..128].copy_from_slice(&bit_len.to_be_bytes());
        let blk = self.buf;
        Self::compress(&mut self.h, &blk);
        let mut out = [0u8; 64];
        for i in 0..8 {
            out[i * 8..(i + 1) * 8].copy_from_slice(&self.h[i].to_be_bytes());
        }
        out
    }
}

// ---- GF(2^255 - 19) Field Element (16 x 16-bit signed limbs, TweetNaCl style) -------------------

#[derive(Clone, Copy, PartialEq, Eq)]
struct Fe([i64; 16]);

impl Fe {
    const ZERO: Self = Self([0; 16]);
    const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    const D: Self = Self([
        0x78a3, 0x1359, 0x4dca, 0x75eb, 0xd8ab, 0x4141, 0x0a4d, 0x0070,
        0xe898, 0x7779, 0x4079, 0x8cc7, 0xfe73, 0x2b6f, 0x6cee, 0x5203,
    ]);
    const D2: Self = Self([
        0xf159, 0x26b2, 0x9b94, 0xebd6, 0xb156, 0x8283, 0x149a, 0x00e0,
        0xd130, 0xeef3, 0x80f2, 0x198e, 0xfce7, 0x56df, 0xd9dc, 0x2406,
    ]);
    const SQRT_M1: Self = Self([
        0xa0b0, 0x4a0e, 0x1b27, 0xc4ee, 0xe478, 0xad2f, 0x1806, 0x2f43,
        0xd7a7, 0x3dfb, 0x0099, 0x2b4d, 0xdf0b, 0x4fc1, 0x2480, 0x2b83,
    ]);

    fn carry(mut o: [i64; 16]) -> Self {
        for i in 0..16 {
            o[i] += 1 << 16;
            let c = o[i] >> 16;
            let next = if i < 15 { i + 1 } else { 0 };
            let mult = if i < 15 { 1 } else { 38 };
            o[next] += (c - 1) * mult;
            o[i] -= c << 16;
        }
        Self(o)
    }

    fn from_bytes(s: &[u8; 32]) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = (s[2 * i] as i64) + ((s[2 * i + 1] as i64) << 8);
        }
        o[15] &= 0x7fff;
        Self(o)
    }

    fn to_bytes(self) -> [u8; 32] {
        let mut t = Self::carry(Self::carry(Self::carry(self.0).0).0).0;
        let mut m = [0i64; 16];
        for _ in 0..2 {
            m[0] = t[0] - 0xffed;
            for i in 1..15 {
                m[i] = t[i] - 0xffff - ((m[i - 1] >> 16) & 1);
                m[i - 1] &= 0xffff;
            }
            m[15] = t[15] - 0x7fff - ((m[14] >> 16) & 1);
            let b = (m[15] >> 16) & 1;
            m[14] &= 0xffff;
            let swap = 1 - b;
            for i in 0..16 {
                let d = (t[i] ^ m[i]) & (-swap);
                t[i] ^= d;
            }
        }
        let mut o = [0u8; 32];
        for i in 0..16 {
            o[2 * i] = (t[i] & 0xff) as u8;
            o[2 * i + 1] = ((t[i] >> 8) & 0xff) as u8;
        }
        o
    }

    fn sq(self) -> Self {
        self * self
    }

    fn pow2523(self) -> Self {
        let mut c = self;
        for a in (0..251).rev() {
            c = c.sq();
            if a != 1 {
                c = c * self;
            }
        }
        c
    }

    fn inv(self) -> Self {
        let mut c = self;
        for a in (0..254).rev() {
            c = c.sq();
            if a != 2 && a != 4 {
                c = c * self;
            }
        }
        c
    }

    fn is_zero(self) -> bool {
        let b = self.to_bytes();
        let mut acc = 0u8;
        for x in b {
            acc |= x;
        }
        acc == 0
    }

    fn cswap(a: &mut Self, b: &mut Self, swap: u8) {
        let mask = -(swap as i64);
        for i in 0..16 {
            let d = (a.0[i] ^ b.0[i]) & mask;
            a.0[i] ^= d;
            b.0[i] ^= d;
        }
    }
}

impl Add for Fe {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = self.0[i] + rhs.0[i];
        }
        Self(o)
    }
}

impl Sub for Fe {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let mut o = [0i64; 16];
        for i in 0..16 {
            o[i] = self.0[i] - rhs.0[i];
        }
        Self(o)
    }
}

impl Neg for Fe {
    type Output = Self;
    fn neg(self) -> Self {
        Fe::ZERO - self
    }
}

impl Mul for Fe {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut t = [0i64; 31];
        for i in 0..16 {
            for j in 0..16 {
                t[i + j] += self.0[i] * rhs.0[j];
            }
        }
        for i in 0..15 {
            t[i] += 38 * t[i + 16];
        }
        let mut o = [0i64; 16];
        o.copy_from_slice(&t[..16]);
        Self::carry(Self::carry(o).0)
    }
}

// ---- Extended Twisted Edwards Curve Point `(X, Y, Z, T)` ----------------------------------------

#[derive(Clone, Copy)]
struct Point {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl Point {
    const ID: Self = Self { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };

    fn base() -> Self {
        let bx = Fe([
            0xd51a, 0x8f25, 0x2d60, 0xc956, 0xa7b2, 0x9525, 0xc760, 0x692c,
            0xdc5c, 0xfdd6, 0xe231, 0xc0a4, 0x53fe, 0xcd6e, 0x36d3, 0x2169,
        ]);
        let by = Fe([
            0x6658, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666,
            0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666,
        ]);
        Self { x: bx, y: by, z: Fe::ONE, t: bx * by }
    }

    fn add(self, q: Self) -> Self {
        let a = (self.y - self.x) * (q.y - q.x);
        let b = (self.y + self.x) * (q.y + q.x);
        let c = self.t * q.t * Fe::D2;
        let d = (self.z * q.z) + (self.z * q.z);
        let e = b - a;
        let f = d - c;
        let g = d + c;
        let h = b + a;
        Self { x: e * f, y: g * h, z: f * g, t: e * h }
    }

    fn cswap(a: &mut Self, b: &mut Self, swap: u8) {
        Fe::cswap(&mut a.x, &mut b.x, swap);
        Fe::cswap(&mut a.y, &mut b.y, swap);
        Fe::cswap(&mut a.z, &mut b.z, swap);
        Fe::cswap(&mut a.t, &mut b.t, swap);
    }

    /// Constant-time double-and-add scalar multiplication (zero secret-dependent branches).
    fn scalar_mul(self, s: &[u8; 32]) -> Self {
        let mut p = Self::ID;
        let mut q = self;
        for byte in s.iter().rev() {
            for bit in (0..8).rev() {
                let b = (byte >> bit) & 1;
                Self::cswap(&mut p, &mut q, b);
                q = q.add(p);
                p = p.add(p);
                Self::cswap(&mut p, &mut q, b);
            }
        }
        p
    }

    fn is_identity(self) -> bool {
        self.x.is_zero() && (self.y - self.z).is_zero()
    }

    fn is_small_order(self) -> bool {
        let p2 = self.add(self);
        let p4 = p2.add(p2);
        let p8 = p4.add(p4);
        p8.is_identity()
    }

    fn pack(self) -> [u8; 32] {
        let zi = self.z.inv();
        let tx = self.x * zi;
        let ty = self.y * zi;
        let mut r = ty.to_bytes();
        r[31] ^= (tx.to_bytes()[0] & 1) << 7;
        r
    }

    /// RFC 8032 §5.1.3 strict canonical point decoding:
    /// - Rejects non-canonical `y >= 2^255 - 19`.
    /// - Rejects `x == 0` with sign bit `parity == 1`.
    fn unpack(s: &[u8; 32]) -> Option<Self> {
        // Canonical check: masked y must be strictly less than p = 2^255 - 19.
        let mut y_bytes = *s;
        y_bytes[31] &= 0x7f;
        let mut lt_p = false;
        for i in (0..32).rev() {
            let pi = match i {
                0 => 0xed,
                31 => 0x7f,
                _ => 0xff,
            };
            if y_bytes[i] < pi {
                lt_p = true;
                break;
            }
            if y_bytes[i] > pi {
                return None;
            }
        }
        if !lt_p {
            return None;
        }
        let y = Fe::from_bytes(s);
        let num = y.sq() - Fe::ONE;
        let den = (Fe::D * y.sq()) + Fe::ONE;
        let den2 = den.sq();
        let den3 = den2 * den;
        let den7 = den3 * den2 * den2;
        let mut rx = num * den3 * (num * den7).pow2523();
        let chk = den * rx.sq();
        if !(chk - num).is_zero() {
            if !(chk + num).is_zero() {
                return None;
            }
            rx = rx * Fe::SQRT_M1;
        }
        let parity = (s[31] >> 7) & 1;
        if rx.is_zero() {
            if parity == 1 {
                return None;
            }
        } else if (rx.to_bytes()[0] & 1) != parity {
            rx = -rx;
        }
        Some(Self { x: rx, y, z: Fe::ONE, t: rx * y })
    }
}

/// Group order `L = 2^252 + 27742317777372353535851937790883648493` in little-endian bytes.
const L_BYTES: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
    0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
];

fn reduce_mod_l(h: &[u8; 64]) -> [u8; 32] {
    let mut x = [0i64; 64];
    for i in 0..64 {
        x[i] = h[i] as i64;
    }
    for i in (32..64).rev() {
        let mut carry = 0i64;
        for j in (i - 32)..(i - 12) {
            x[j] += carry - 16 * x[i] * (L_BYTES[j - (i - 32)] as i64);
            carry = (x[j] + 128) >> 8;
            x[j] -= carry << 8;
        }
        x[i - 12] += carry;
        x[i] = 0;
    }
    let mut carry = 0i64;
    for j in 0..32 {
        x[j] += carry - (x[31] >> 4) * (L_BYTES[j] as i64);
        carry = x[j] >> 8;
        x[j] &= 255;
    }
    for j in 0..32 {
        x[j] -= carry * (L_BYTES[j] as i64);
    }
    let mut out = [0u8; 32];
    for i in 0..31 {
        x[i + 1] += x[i] >> 8;
        out[i] = (x[i] & 255) as u8;
    }
    out[31] = (x[31] & 255) as u8;
    out
}

fn scalar_is_canonical(s: &[u8; 32]) -> bool {
    for i in (0..32).rev() {
        if s[i] < L_BYTES[i] {
            return true;
        }
        if s[i] > L_BYTES[i] {
            return false;
        }
    }
    false
}

/// Verifies an RFC 8032 Ed25519 signature (`64 B`) over `msg` under `pubkey` (`32 B`).
pub fn verify_ed25519(pubkey: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
    let mut r_bytes = [0u8; 32];
    let mut s_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&sig[..32]);
    s_bytes.copy_from_slice(&sig[32..]);
    if !scalar_is_canonical(&s_bytes) {
        return false;
    }
    let Some(a_pt) = Point::unpack(pubkey) else {
        return false;
    };
    if a_pt.is_small_order() {
        return false;
    }
    let Some(r_pt) = Point::unpack(&r_bytes) else {
        return false;
    };
    let mut h = Sha512::new();
    h.update(&r_bytes);
    h.update(pubkey);
    h.update(msg);
    let k = reduce_mod_l(&h.finalize());

    let sb = Point::base().scalar_mul(&s_bytes);
    let rhs = r_pt.add(a_pt.scalar_mul(&k));
    sb.pack() == rhs.pack()
}

/// Derives the 32-byte Ed25519 public key from a 32-byte secret seed (build-time / server signing).
#[cfg(not(target_arch = "wasm32"))]
pub fn public_key_from_seed(seed: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha512::new();
    h.update(seed);
    let mut az = h.finalize();
    az[0] &= 248;
    az[31] &= 127;
    az[31] |= 64;
    let mut a = [0u8; 32];
    a.copy_from_slice(&az[..32]);
    Point::base().scalar_mul(&a).pack()
}

/// Signs `msg` with a 32-byte Ed25519 secret seed (RFC 8032 deterministic signing).
#[cfg(not(target_arch = "wasm32"))]
pub fn sign_ed25519(seed: &[u8; 32], msg: &[u8]) -> [u8; 64] {
    let mut h = Sha512::new();
    h.update(seed);
    let mut az = h.finalize();
    az[0] &= 248;
    az[31] &= 127;
    az[31] |= 64;
    let mut a = [0u8; 32];
    a.copy_from_slice(&az[..32]);
    let pubkey = Point::base().scalar_mul(&a).pack();

    let mut hr = Sha512::new();
    hr.update(&az[32..64]);
    hr.update(msg);
    let r = reduce_mod_l(&hr.finalize());
    let r_bytes = Point::base().scalar_mul(&r).pack();

    let mut hk = Sha512::new();
    hk.update(&r_bytes);
    hk.update(&pubkey);
    hk.update(msg);
    let k = reduce_mod_l(&hk.finalize());

    // s = (r + k * a) mod L
    let mut acc = [0u64; 64];
    for i in 0..32 {
        acc[i] = r[i] as u64;
    }
    for i in 0..32 {
        for j in 0..32 {
            acc[i + j] += (k[i] as u64) * (a[j] as u64);
        }
    }
    let mut bytes64 = [0u8; 64];
    let mut carry = 0u64;
    for i in 0..64 {
        let v = acc[i] + carry;
        bytes64[i] = (v & 0xff) as u8;
        carry = v >> 8;
    }
    let s = reduce_mod_l(&bytes64);

    let mut sig = [0u8; 64];
    sig[..32].copy_from_slice(&r_bytes);
    sig[32..].copy_from_slice(&s);
    sig
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc8032_test_vector_1_empty_message() {
        // RFC 8032 §7.1 TEST 1 (empty message)
        let seed: [u8; 32] = [
            0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
            0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
            0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
            0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60,
        ];
        let expected_pk: [u8; 32] = [
            0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
            0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
            0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
            0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a,
        ];
        let expected_sig: [u8; 64] = [
            0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72,
            0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
            0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74,
            0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
            0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac,
            0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
            0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24,
            0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b,
        ];
        let pk = public_key_from_seed(&seed);
        assert_eq!(pk, expected_pk);
        let sig = sign_ed25519(&seed, b"");
        assert_eq!(sig, expected_sig);
        assert!(verify_ed25519(&pk, b"", &sig));
        assert!(!verify_ed25519(&pk, b"x", &sig));
        let mut bad_sig = sig;
        bad_sig[0] ^= 1;
        assert!(!verify_ed25519(&pk, b"", &bad_sig));
    }

    #[test]
    fn rejects_non_canonical_y_negative_zero_x_and_small_order_keys() {
        // 1. Non-canonical y = p (2^255 - 19)
        let mut y_eq_p = [0xffu8; 32];
        y_eq_p[0] = 0xed;
        y_eq_p[31] = 0x7f;
        assert!(Point::unpack(&y_eq_p).is_none());

        // 2. y = 1 gives x = 0; parity bit 1 MUST be rejected (RFC 8032 §5.1.3)
        let mut neg_zero_x = [0u8; 32];
        neg_zero_x[0] = 1;
        neg_zero_x[31] = 0x80;
        assert!(Point::unpack(&neg_zero_x).is_none());

        // 3. Identity point (y = 1, parity = 0) is order 1 (small-order) -> rejected in verify!
        let mut id_pk = [0u8; 32];
        id_pk[0] = 1;
        let mut zero_sig = [0u8; 64];
        zero_sig[0] = 1; // R = ID, S = 0 -> without small-order check, 0*B == ID + k*ID would pass!
        assert!(!verify_ed25519(&id_pk, b"forged", &zero_sig));
    }
}
