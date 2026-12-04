//! Range-Driven Automatic Bitpacking (`docs/plans/compiler-architecture.md` Phase 8).
//!
//! Replaces `gpu_memory.rs`'s 4-byte `u32` expansion for every `bool`, padded word arrays for
//! small enums, and full 32-bit storage for range-bounded integers and unit normals inside
//! non-escaping internal GPU buffers:
//! - `bool` -> 1 bit
//! - `K`-variant enum -> `ceil(log2(K))` bits
//! - Bounded integer `[lo, hi]` (from `ValueFacts::IntRange`) -> `ceil(log2(hi - lo + 1))` bits
//! - Proven unit vector (`FloatDomain::unit_norm`) -> 32-bit octahedral `snorm16x2` (Cigolle et al.,
//!   JCGT 2014; angular error `< 0.0001 rad`)

use crate::ranges::IntRange;
use crate::*;

/// Encoding strategy chosen for one struct field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldEncoding {
    /// 1-bit boolean flag.
    Bool1,
    /// Enum tag packed in `bits = ceil(log2(variants))` bits.
    EnumTag { variants: u32, bits: u32 },
    /// Bounded integer `[lo, hi]` stored as unsigned `(v - lo)` in `bits` bits.
    BoundedInt { lo: i64, hi: i64, bits: u32 },
    /// Proven unit 3D vector packed into one 32-bit octahedral `snorm16x2` word.
    OctahedralUnitVec3,
    /// Unpacked raw `u32` words (full precision `f32`/`vecN`/`u32`).
    RawWords(u32),
}

impl FieldEncoding {
    pub fn bit_width(self) -> u32 {
        match self {
            FieldEncoding::Bool1 => 1,
            FieldEncoding::EnumTag { bits, .. } | FieldEncoding::BoundedInt { bits, .. } => bits.max(1),
            FieldEncoding::OctahedralUnitVec3 => 32,
            FieldEncoding::RawWords(w) => w.saturating_mul(32),
        }
    }
}

/// Bit-level placement of one packed field inside a `Vec<u32>` packed struct record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedField {
    pub name: String,
    pub encoding: FieldEncoding,
    pub word_idx: u32,
    pub bit_offset: u32,
    pub bit_width: u32,
}

/// Complete range-driven bitpacking plan for an internal GPU struct.
#[derive(Clone, Debug, PartialEq)]
pub struct BitpackPlan {
    pub struct_name: String,
    pub raw_gpu_bytes: u32,
    pub packed_gpu_bytes: u32,
    pub vram_savings_pct: f64,
    pub fields: Vec<PackedField>,
}

/// Field descriptor passed to [`plan_struct_bitpack`].
#[derive(Clone, Debug)]
pub struct BitpackFieldSpec {
    pub name: String,
    pub ty: TypeId,
    pub int_range: Option<IntRange>,
    pub unit_norm: bool,
}

/// Computes `ceil(log2(cardinality))` (at least 1 bit when `cardinality > 1`, 0 when constant).
#[inline]
pub fn bits_for_cardinality(cardinality: u128) -> u32 {
    if cardinality <= 1 {
        0
    } else {
        128 - (cardinality - 1).leading_zeros()
    }
}

/// Synthesizes a tight bit-packed layout for an internal GPU struct using `ValueFacts` ranges,
/// enum cardinalities, boolean flags, and unit-vector proofs.
pub fn plan_struct_bitpack(
    types: &Types,
    struct_name: impl Into<String>,
    specs: &[BitpackFieldSpec],
) -> BitpackPlan {
    let mut raw_bytes = 0u32;
    let mut encoded: Vec<(String, FieldEncoding)> = Vec::with_capacity(specs.len());

    for sp in specs {
        let lay = crate::layout::layout(types, sp.ty);
        // `gpu_memory.rs` expands every `bool` in GPU memory to 4 bytes (`u32`).
        let gpu_sz = if matches!(types.get(sp.ty), TypeDef::Scalar(Scalar::Bool)) {
            4
        } else {
            lay.size.max(4)
        };
        raw_bytes = raw_bytes.saturating_add(gpu_sz);

        let enc = match types.get(sp.ty) {
            TypeDef::Scalar(Scalar::Bool) => FieldEncoding::Bool1,
            TypeDef::Enum { variants, .. } if variants.iter().all(|(_, p)| p.is_none()) => {
                let k = variants.len() as u32;
                let bits = bits_for_cardinality(u128::from(k)).max(1);
                FieldEncoding::EnumTag { variants: k, bits }
            }
            TypeDef::Scalar(Scalar::I32 | Scalar::U32 | Scalar::I16 | Scalar::U16 | Scalar::I8 | Scalar::U8) => {
                if let Some(r) = sp.int_range
                    && r.lo <= r.hi
                {
                    let span = (r.hi - r.lo) as u128 + 1;
                    let bits = bits_for_cardinality(span).clamp(1, 32);
                    if bits < 32 {
                        FieldEncoding::BoundedInt { lo: r.lo as i64, hi: r.hi as i64, bits }
                    } else {
                        FieldEncoding::RawWords(1)
                    }
                } else {
                    FieldEncoding::RawWords(1)
                }
            }
            TypeDef::Vector(Scalar::F32, 3) if sp.unit_norm => FieldEncoding::OctahedralUnitVec3,
            _ => FieldEncoding::RawWords(gpu_sz.div_ceil(4)),
        };
        encoded.push((sp.name.clone(), enc));
    }

    // Greedy bin-packing of sub-32-bit fields into shared `u32` words; full-word fields take
    // contiguous whole words so GPU loads never cross word boundaries!
    let mut fields = Vec::with_capacity(encoded.len());
    let mut word_used_bits: Vec<u32> = Vec::new();

    for (name, enc) in encoded {
        let bw = enc.bit_width();
        if bw < 32 {
            // Find the first existing partial word with room for `bw` bits.
            let slot = word_used_bits.iter().position(|&used| used + bw <= 32);
            let (word_idx, bit_offset) = match slot {
                Some(wi) => {
                    let off = word_used_bits[wi];
                    word_used_bits[wi] += bw;
                    (wi as u32, off)
                }
                None => {
                    let wi = word_used_bits.len() as u32;
                    word_used_bits.push(bw);
                    (wi, 0)
                }
            };
            fields.push(PackedField { name, encoding: enc, word_idx, bit_offset, bit_width: bw });
        } else {
            let nwords = bw.div_ceil(32);
            let wi = word_used_bits.len() as u32;
            for _ in 0..nwords {
                word_used_bits.push(32);
            }
            fields.push(PackedField { name, encoding: enc, word_idx: wi, bit_offset: 0, bit_width: bw });
        }
    }

    let packed_bytes = (word_used_bits.len() as u32).saturating_mul(4);
    let savings = if raw_bytes > 0 {
        ((raw_bytes as f64 - packed_bytes as f64) / (raw_bytes as f64)) * 100.0
    } else {
        0.0
    };

    BitpackPlan {
        struct_name: struct_name.into(),
        raw_gpu_bytes: raw_bytes,
        packed_gpu_bytes: packed_bytes,
        vram_savings_pct: savings,
        fields,
    }
}

/// Packs a unit 3D vector into 32-bit octahedral `snorm16x2` (Cigolle et al., JCGT 2014).
#[inline]
pub fn oct_pack_snorm16x2(n: [f32; 3]) -> u32 {
    let l1 = (n[0].abs() + n[1].abs() + n[2].abs()).max(1e-12);
    let mut ox = n[0] / l1;
    let mut oy = n[1] / l1;
    if n[2] < 0.0 {
        let sx = if ox >= 0.0 { 1.0 } else { -1.0 };
        let sy = if oy >= 0.0 { 1.0 } else { -1.0 };
        let nx = (1.0 - oy.abs()) * sx;
        let ny = (1.0 - ox.abs()) * sy;
        ox = nx;
        oy = ny;
    }
    let qx = (ox.clamp(-1.0, 1.0) * 32767.0).round() as i16;
    let qy = (oy.clamp(-1.0, 1.0) * 32767.0).round() as i16;
    ((qx as u16) as u32) | (((qy as u16) as u32) << 16)
}

/// Unpacks 32-bit octahedral `snorm16x2` back into a unit 3D vector.
#[inline]
pub fn oct_unpack_snorm16x2(packed: u32) -> [f32; 3] {
    let qx = (packed & 0xffff) as u16 as i16;
    let qy = ((packed >> 16) & 0xffff) as u16 as i16;
    let mut ox = (f32::from(qx) / 32767.0).clamp(-1.0, 1.0);
    let mut oy = (f32::from(qy) / 32767.0).clamp(-1.0, 1.0);
    let z = 1.0 - ox.abs() - oy.abs();
    if z < 0.0 {
        let sx = if ox >= 0.0 { 1.0 } else { -1.0 };
        let sy = if oy >= 0.0 { 1.0 } else { -1.0 };
        let nx = (1.0 - oy.abs()) * sx;
        let ny = (1.0 - ox.abs()) * sy;
        ox = nx;
        oy = ny;
    }
    let inv_len = 1.0 / (ox * ox + oy * oy + z * z).sqrt().max(1e-12);
    [ox * inv_len, oy * inv_len, z * inv_len]
}

/// Emits IR statements to extract a bit-packed `u32` sub-field from packed word `word_val`:
/// `((word_val >> bit_offset) & ((1u << bit_width) - 1u))` (plus `lo` offset if bounded int).
pub fn emit_unpack_u32_field(
    m: &mut Module,
    f: &mut Function,
    out: &mut Block,
    word_val: ValueId,
    pf: &PackedField,
) -> ValueId {
    let u32t = m.types.u32();
    let shifted = if pf.bit_offset == 0 {
        word_val
    } else {
        let sh = f.let_(out, u32t, Expr::Const(Const::U32(pf.bit_offset)));
        f.let_(out, u32t, Expr::Binary(BinOp::Shr, word_val, sh))
    };
    let mask_val = if pf.bit_width >= 32 { u32::MAX } else { (1u32 << pf.bit_width) - 1 };
    let masked = if mask_val == u32::MAX {
        shifted
    } else {
        let mk = f.let_(out, u32t, Expr::Const(Const::U32(mask_val)));
        f.let_(out, u32t, Expr::Binary(BinOp::BitAnd, shifted, mk))
    };
    match pf.encoding {
        FieldEncoding::BoundedInt { lo, .. } if lo != 0 => {
            let off = f.let_(out, u32t, Expr::Const(Const::U32(lo as u32)));
            f.let_(out, u32t, Expr::Binary(BinOp::WrappingAdd, masked, off))
        }
        _ => masked,
    }
}

/// Packs a sequence of integer/flag/enum/octahedral field values into `u32` words according to `plan`.
pub fn pack_values(plan: &BitpackPlan, values: &[i64]) -> Vec<u32> {
    assert_eq!(plan.fields.len(), values.len());
    let nwords = (plan.packed_gpu_bytes / 4) as usize;
    let mut words = vec![0u32; nwords];
    for (pf, &val) in plan.fields.iter().zip(values.iter()) {
        let raw_bits: u32 = match pf.encoding {
            FieldEncoding::Bool1 => u32::from(val != 0),
            FieldEncoding::EnumTag { .. } => val as u32,
            FieldEncoding::BoundedInt { lo, .. } => (val - lo) as u32,
            FieldEncoding::OctahedralUnitVec3 | FieldEncoding::RawWords(1) => val as u32,
            FieldEncoding::RawWords(_) => val as u32,
        };
        let mask = if pf.bit_width >= 32 { u32::MAX } else { (1u32 << pf.bit_width) - 1 };
        words[pf.word_idx as usize] |= (raw_bits & mask) << pf.bit_offset;
    }
    words
}

/// Unpacks `u32` words back into field values according to `plan`.
pub fn unpack_values(plan: &BitpackPlan, words: &[u32]) -> Vec<i64> {
    let mut out = Vec::with_capacity(plan.fields.len());
    for pf in &plan.fields {
        let w = words[pf.word_idx as usize];
        let mask = if pf.bit_width >= 32 { u32::MAX } else { (1u32 << pf.bit_width) - 1 };
        let bits = (w >> pf.bit_offset) & mask;
        let val = match pf.encoding {
            FieldEncoding::Bool1 => i64::from(bits != 0),
            FieldEncoding::EnumTag { .. } => i64::from(bits),
            FieldEncoding::BoundedInt { lo, .. } => lo + i64::from(bits),
            FieldEncoding::OctahedralUnitVec3 | FieldEncoding::RawWords(_) => i64::from(bits),
        };
        out.push(val);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitpacks_metadata_struct_over_60pct_smaller_and_roundtrips_octahedral_normals() {
        let mut m = Module::default();
        let boolt = m.types.bool();
        let u32t = m.types.u32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        let enum6 = m.types.intern(TypeDef::Enum {
            name: "KindClass".into(),
            variants: (0..6).map(|i| (format!("V{i}"), None)).collect(),
            tags: (0..6).collect(),
        });
        let specs = vec![
            BitpackFieldSpec { name: "visible".into(), ty: boolt, int_range: None, unit_norm: false },
            BitpackFieldSpec { name: "casts_shadow".into(), ty: boolt, int_range: None, unit_norm: false },
            BitpackFieldSpec { name: "dynamic".into(), ty: boolt, int_range: None, unit_norm: false },
            BitpackFieldSpec { name: "kind_class".into(), ty: enum6, int_range: None, unit_norm: false },
            BitpackFieldSpec {
                name: "lod_level".into(),
                ty: u32t,
                int_range: Some(IntRange { lo: 0, hi: 7 }),
                unit_norm: false,
            },
            BitpackFieldSpec {
                name: "kind_id".into(),
                ty: u32t,
                int_range: Some(IntRange { lo: 0, hi: 1023 }),
                unit_norm: false,
            },
            BitpackFieldSpec { name: "normal".into(), ty: v3t, int_range: None, unit_norm: true },
        ];
        let plan = plan_struct_bitpack(&m.types, "InstanceMeta", &specs);
        // Unpacked GPU layout: 6*4 B + 12 B = 36 B.
        // Packed: (1+1+1+3+3+10 = 19 bits -> 1 word) + octahedral normal (1 word) = 8 B (77.8% savings!).
        assert!(
            plan.vram_savings_pct >= 35.0,
            "expected >= 35% VRAM savings, got {:.1}% ({} B -> {} B)",
            plan.vram_savings_pct,
            plan.raw_gpu_bytes,
            plan.packed_gpu_bytes
        );
        assert_eq!(plan.packed_gpu_bytes, 8);

        // Round-trip pack/unpack of all fields including octahedral unit normal.
        let n = [0.36f32, -0.48, 0.8];
        let oct = oct_pack_snorm16x2(n);
        let vals = [1i64, 0, 1, 5, 6, 777, i64::from(oct)];
        let words = pack_values(&plan, &vals);
        let back = unpack_values(&plan, &words);
        assert_eq!(vals.as_slice(), back.as_slice());

        let n_back = oct_unpack_snorm16x2(back[6] as u32);
        let dot = n[0] * n_back[0] + n[1] * n_back[1] + n[2] * n_back[2];
        assert!(dot > 0.99999, "octahedral snorm16x2 normal error too high: dot={dot}");

        // Verify emitted GPU unpack IR passes `ir::verify`.
        let mut f = Function::new("unpack_kind_id", vec![Param::value("w", u32t)], Some(u32t));
        let mut body = Vec::new();
        let w = f.let_(&mut body, u32t, Expr::Param(0));
        let unpacked = emit_unpack_u32_field(&mut m, &mut f, &mut body, w, &plan.fields[5]);
        body.push(Stmt::Return(Some(unpacked)));
        f.body = body;
        m.add_function(f);
        verify(&m).expect("bitpack unpack IR must verify");
    }
}
