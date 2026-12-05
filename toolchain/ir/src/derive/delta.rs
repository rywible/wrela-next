//! Compiler-Derived Deterministic MMO Delta Codecs (`std::derive::delta_codec`,
//! `docs/plans/compiler-architecture.md` Phase 10.1).
//!
//! Synthesizes minimal, bit-identical delta encoders and decoders from a `@deterministic` state
//! struct schema and compiler-proven `ValueFacts` (`IntRange`, `FloatDomain`, enum cardinality):
//! - Hierarchical dirty-field bitmasks: unchanged sub-structs cost 1 bit (`0`).
//! - Exact tolerance-driven float quantization: `bits = ceil(log2((hi - lo) / (2 * tol) + 1))`
//!   (e.g. `[-512 m, 512 m]` at `1 mm` tolerance packs into 19–20 bits automatically).
//! - Deterministic 256-bit `pair_id` schema digest guaranteeing bit-identical layout between
//!   client WASM (`game.wasm`) and authoritative server WASM (`server/game.wasm`).

use crate::bitpack::{oct_pack_snorm16x2, oct_unpack_snorm16x2};
use crate::facts::FloatDomain;
use crate::ranges::IntRange;
use crate::*;
use sha2::{Digest, Sha256};

/// Exact LSB-first bitstream writer.
#[derive(Clone, Debug, Default)]
pub struct BitWriter {
    bytes: Vec<u8>,
    bit_len: usize,
}

impl BitWriter {
    pub fn new() -> Self {
        Self::default()
    }

    /// Writes the lowest `bits` (1..=64) of `val`.
    pub fn write_bits(&mut self, val: u64, bits: u32) {
        debug_assert!(bits <= 64);
        for b in 0..bits {
            let bit = ((val >> b) & 1) as u8;
            let byte_idx = self.bit_len >> 3;
            let bit_off = self.bit_len & 7;
            if byte_idx >= self.bytes.len() {
                self.bytes.push(0);
            }
            self.bytes[byte_idx] |= bit << bit_off;
            self.bit_len += 1;
        }
    }

    pub fn write_bool(&mut self, v: bool) {
        self.write_bits(u64::from(v), 1);
    }

    pub fn bit_len(&self) -> usize {
        self.bit_len
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

/// Exact LSB-first bitstream reader.
pub struct BitReader<'a> {
    bytes: &'a [u8],
    bit_pos: usize,
}

impl<'a> BitReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, bit_pos: 0 }
    }

    pub fn read_bits(&mut self, bits: u32) -> Result<u64> {
        debug_assert!(bits <= 64);
        if self.bit_pos + bits as usize > self.bytes.len() * 8 {
            return Err(Error::internal("delta bitstream truncated"));
        }
        let mut out = 0u64;
        for b in 0..bits {
            let byte_idx = self.bit_pos >> 3;
            let bit_off = self.bit_pos & 7;
            let bit = (self.bytes[byte_idx] >> bit_off) & 1;
            out |= u64::from(bit) << b;
            self.bit_pos += 1;
        }
        Ok(out)
    }

    pub fn read_bool(&mut self) -> Result<bool> {
        Ok(self.read_bits(1)? != 0)
    }
}

/// Physical field encoding specification derived from Wrela types + `ValueFacts`.
#[derive(Clone, Debug, PartialEq)]
pub enum DeltaFieldSpec {
    Bool,
    Enum { variants: u32 },
    BoundedInt { lo: i64, hi: i64 },
    QuantizedFloat { lo: f32, hi: f32, tolerance: f32 },
    OctahedralUnitVec3,
    RawU32,
    SubStruct(Vec<DeltaField>),
}

/// Named field inside a deterministic delta codec schema.
#[derive(Clone, Debug, PartialEq)]
pub struct DeltaField {
    pub name: String,
    pub spec: DeltaFieldSpec,
}

/// Runtime value corresponding to a [`DeltaFieldSpec`].
#[derive(Clone, Debug, PartialEq)]
pub enum DeltaValue {
    Bool(bool),
    Enum(u32),
    Int(i64),
    Float(f32),
    UnitVec3([f32; 3]),
    RawU32(u32),
    SubStruct(Vec<DeltaValue>),
}

/// Compiled delta codec schema with deterministic SHA-256 `pair_id` for client/server parity.
#[derive(Clone, Debug, PartialEq)]
pub struct DeltaCodecSchema {
    pub struct_name: String,
    pub fields: Vec<DeltaField>,
    pub pair_id: [u8; 32],
}

/// Computes the exact bit width needed to quantize `[lo, hi]` with max error `<= tolerance`.
pub fn quantized_float_bits(lo: f32, hi: f32, tolerance: f32) -> u32 {
    let span = (hi - lo).max(0.0) as f64;
    let step = (2.0 * tolerance.max(1e-7)) as f64;
    let levels = (span / step).ceil().max(1.0) as u64;
    bits_for_cardinality(levels + 1).clamp(1, 32)
}

/// Minimum bit width for `n` distinct states (`0..n`).
pub fn bits_for_cardinality(n: u64) -> u32 {
    if n <= 1 {
        1
    } else {
        64 - (n - 1).leading_zeros()
    }
}

impl DeltaFieldSpec {
    /// Raw uncompressed WGSL/CPU struct bytes this field occupies without delta compression.
    pub fn raw_bytes(&self) -> usize {
        match self {
            DeltaFieldSpec::Bool
            | DeltaFieldSpec::Enum { .. }
            | DeltaFieldSpec::BoundedInt { .. }
            | DeltaFieldSpec::QuantizedFloat { .. }
            | DeltaFieldSpec::RawU32 => 4,
            DeltaFieldSpec::OctahedralUnitVec3 => 12,
            DeltaFieldSpec::SubStruct(fs) => fs.iter().map(|f| f.spec.raw_bytes()).sum(),
        }
    }

    /// Encoded bit width of a changed leaf value.
    pub fn leaf_bits(&self) -> u32 {
        match self {
            DeltaFieldSpec::Bool => 1,
            DeltaFieldSpec::Enum { variants } => bits_for_cardinality(u64::from((*variants).max(1))),
            DeltaFieldSpec::BoundedInt { lo, hi } => {
                let span = (hi.saturating_sub(*lo)).max(0) as u64;
                bits_for_cardinality(span.saturating_add(1))
            }
            DeltaFieldSpec::QuantizedFloat { lo, hi, tolerance } => {
                quantized_float_bits(*lo, *hi, *tolerance)
            }
            DeltaFieldSpec::OctahedralUnitVec3 | DeltaFieldSpec::RawU32 => 32,
            DeltaFieldSpec::SubStruct(_) => 0,
        }
    }

    /// Quantizes a float value to its canonical integer code in `0..=(2^bits - 1)`.
    pub fn quantize_float(v: f32, lo: f32, hi: f32, tolerance: f32) -> u64 {
        let bits = quantized_float_bits(lo, hi, tolerance);
        let max_q = (1u64 << bits) - 1;
        let t = if hi > lo { ((v - lo) / (hi - lo)).clamp(0.0, 1.0) } else { 0.0 };
        ((t as f64) * (max_q as f64)).round() as u64
    }

    /// Dequantizes a canonical integer code back to `f32` within `<= tolerance`.
    pub fn dequantize_float(code: u64, lo: f32, hi: f32, tolerance: f32) -> f32 {
        let bits = quantized_float_bits(lo, hi, tolerance);
        let max_q = ((1u64 << bits) - 1).max(1);
        let t = (code.min(max_q) as f64) / (max_q as f64);
        (lo as f64 + t * ((hi - lo) as f64)) as f32
    }
}

/// Synthesizes a [`DeltaFieldSpec`] from a Wrela IR type + compiler-proven [`ValueFacts`].
pub fn derive_field_spec_from_ir(
    types: &Types,
    ty: TypeId,
    int_range: Option<IntRange>,
    float_domain: Option<FloatDomain>,
    float_tolerance: f32,
) -> DeltaFieldSpec {
    match types.get(ty) {
        TypeDef::Scalar(Scalar::Bool) => DeltaFieldSpec::Bool,
        TypeDef::Enum { variants, .. } => DeltaFieldSpec::Enum { variants: variants.len() as u32 },
        TypeDef::Scalar(Scalar::I32 | Scalar::U32) => {
            if let Some(r) = int_range
                && r.lo <= r.hi
                && r.lo > i64::MIN as i128 / 2
                && r.hi < i64::MAX as i128 / 2
            {
                DeltaFieldSpec::BoundedInt { lo: r.lo as i64, hi: r.hi as i64 }
            } else {
                DeltaFieldSpec::RawU32
            }
        }
        TypeDef::Scalar(Scalar::F32 | Scalar::F16) => {
            if let Some(fd) = float_domain
                && fd.non_nan
                && fd.non_inf
                && fd.lo.is_finite()
                && fd.hi.is_finite()
                && fd.hi > fd.lo
            {
                DeltaFieldSpec::QuantizedFloat {
                    lo: fd.lo as f32,
                    hi: fd.hi as f32,
                    tolerance: float_tolerance,
                }
            } else {
                DeltaFieldSpec::RawU32
            }
        }
        TypeDef::Vector(Scalar::F32, 3) if float_domain.is_some_and(|fd| fd.unit_norm) => {
            DeltaFieldSpec::OctahedralUnitVec3
        }
        TypeDef::Struct { fields, .. } => {
            let sub = fields
                .iter()
                .map(|(n, ft)| DeltaField {
                    name: n.clone(),
                    spec: derive_field_spec_from_ir(types, *ft, None, None, float_tolerance),
                })
                .collect();
            DeltaFieldSpec::SubStruct(sub)
        }
        _ => DeltaFieldSpec::RawU32,
    }
}

impl DeltaCodecSchema {
    /// Builds a schema and computes its deterministic SHA-256 `pair_id` digest.
    pub fn new(struct_name: impl Into<String>, fields: Vec<DeltaField>) -> Self {
        let struct_name = struct_name.into();
        let pair_id = compute_pair_id(&struct_name, &fields);
        Self { struct_name, fields, pair_id }
    }

    pub fn raw_struct_bytes(&self) -> usize {
        self.fields.iter().map(|f| f.spec.raw_bytes()).sum()
    }

    /// Encodes the minimal hierarchical delta transforming `prev` into `next`.
    pub fn encode_delta(&self, prev: &[DeltaValue], next: &[DeltaValue]) -> Result<Vec<u8>> {
        if prev.len() != self.fields.len() || next.len() != self.fields.len() {
            return Err(Error::internal("delta encode field count mismatch"));
        }
        let mut w = BitWriter::new();
        encode_struct_delta(&self.fields, prev, next, &mut w)?;
        Ok(w.into_bytes())
    }

    /// Applies an encoded delta bitstream onto `prev`, reconstructing `next` within tolerance.
    pub fn decode_delta(&self, prev: &[DeltaValue], bytes: &[u8]) -> Result<Vec<DeltaValue>> {
        if prev.len() != self.fields.len() {
            return Err(Error::internal("delta decode field count mismatch"));
        }
        let mut r = BitReader::new(bytes);
        decode_struct_delta(&self.fields, prev, &mut r)
    }
}

fn values_quantized_equal(spec: &DeltaFieldSpec, a: &DeltaValue, b: &DeltaValue) -> bool {
    match (spec, a, b) {
        (DeltaFieldSpec::Bool, DeltaValue::Bool(x), DeltaValue::Bool(y)) => x == y,
        (DeltaFieldSpec::Enum { .. }, DeltaValue::Enum(x), DeltaValue::Enum(y)) => x == y,
        (DeltaFieldSpec::BoundedInt { .. }, DeltaValue::Int(x), DeltaValue::Int(y)) => x == y,
        (
            DeltaFieldSpec::QuantizedFloat { lo, hi, tolerance },
            DeltaValue::Float(x),
            DeltaValue::Float(y),
        ) => {
            DeltaFieldSpec::quantize_float(*x, *lo, *hi, *tolerance)
                == DeltaFieldSpec::quantize_float(*y, *lo, *hi, *tolerance)
        }
        (DeltaFieldSpec::OctahedralUnitVec3, DeltaValue::UnitVec3(x), DeltaValue::UnitVec3(y)) => {
            oct_pack_snorm16x2(*x) == oct_pack_snorm16x2(*y)
        }
        (DeltaFieldSpec::RawU32, DeltaValue::RawU32(x), DeltaValue::RawU32(y)) => x == y,
        (
            DeltaFieldSpec::SubStruct(fs),
            DeltaValue::SubStruct(xs),
            DeltaValue::SubStruct(ys),
        ) => {
            fs.len() == xs.len()
                && xs.len() == ys.len()
                && fs
                    .iter()
                    .zip(xs.iter().zip(ys.iter()))
                    .all(|(f, (x, y))| values_quantized_equal(&f.spec, x, y))
        }
        _ => false,
    }
}

fn encode_struct_delta(
    fields: &[DeltaField],
    prev: &[DeltaValue],
    next: &[DeltaValue],
    w: &mut BitWriter,
) -> Result<()> {
    // Hierarchical dirty-field bitmask: 1 bit per field/sub-struct!
    let mut dirty = Vec::with_capacity(fields.len());
    for i in 0..fields.len() {
        let changed = !values_quantized_equal(&fields[i].spec, &prev[i], &next[i]);
        dirty.push(changed);
        w.write_bool(changed);
    }
    for i in 0..fields.len() {
        if !dirty[i] {
            continue;
        }
        encode_leaf(&fields[i].spec, &prev[i], &next[i], w)?;
    }
    Ok(())
}

fn encode_leaf(
    spec: &DeltaFieldSpec,
    prev: &DeltaValue,
    next: &DeltaValue,
    w: &mut BitWriter,
) -> Result<()> {
    match (spec, prev, next) {
        (DeltaFieldSpec::Bool, _, DeltaValue::Bool(v)) => w.write_bool(*v),
        (DeltaFieldSpec::Enum { .. }, _, DeltaValue::Enum(v)) => {
            w.write_bits(u64::from(*v), spec.leaf_bits());
        }
        (DeltaFieldSpec::BoundedInt { lo, hi }, _, DeltaValue::Int(v)) => {
            let clamped = (*v).clamp(*lo, *hi);
            w.write_bits((clamped - *lo) as u64, spec.leaf_bits());
        }
        (DeltaFieldSpec::QuantizedFloat { lo, hi, tolerance }, _, DeltaValue::Float(v)) => {
            let q = DeltaFieldSpec::quantize_float(*v, *lo, *hi, *tolerance);
            w.write_bits(q, spec.leaf_bits());
        }
        (DeltaFieldSpec::OctahedralUnitVec3, _, DeltaValue::UnitVec3(v)) => {
            w.write_bits(u64::from(oct_pack_snorm16x2(*v)), 32);
        }
        (DeltaFieldSpec::RawU32, _, DeltaValue::RawU32(v)) => {
            w.write_bits(u64::from(*v), 32);
        }
        (
            DeltaFieldSpec::SubStruct(fs),
            DeltaValue::SubStruct(pv),
            DeltaValue::SubStruct(nv),
        ) => {
            encode_struct_delta(fs, pv, nv, w)?;
        }
        _ => return Err(Error::internal("delta encode value/spec mismatch")),
    }
    Ok(())
}

fn decode_struct_delta(
    fields: &[DeltaField],
    prev: &[DeltaValue],
    r: &mut BitReader<'_>,
) -> Result<Vec<DeltaValue>> {
    let mut dirty = Vec::with_capacity(fields.len());
    for _ in 0..fields.len() {
        dirty.push(r.read_bool()?);
    }
    let mut out = prev.to_vec();
    for i in 0..fields.len() {
        if !dirty[i] {
            continue;
        }
        out[i] = decode_leaf(&fields[i].spec, &prev[i], r)?;
    }
    Ok(out)
}

fn decode_leaf(
    spec: &DeltaFieldSpec,
    prev: &DeltaValue,
    r: &mut BitReader<'_>,
) -> Result<DeltaValue> {
    match (spec, prev) {
        (DeltaFieldSpec::Bool, _) => Ok(DeltaValue::Bool(r.read_bool()?)),
        (DeltaFieldSpec::Enum { .. }, _) => Ok(DeltaValue::Enum(r.read_bits(spec.leaf_bits())? as u32)),
        (DeltaFieldSpec::BoundedInt { lo, .. }, _) => {
            let off = r.read_bits(spec.leaf_bits())? as i64;
            Ok(DeltaValue::Int(*lo + off))
        }
        (DeltaFieldSpec::QuantizedFloat { lo, hi, tolerance }, _) => {
            let q = r.read_bits(spec.leaf_bits())?;
            Ok(DeltaValue::Float(DeltaFieldSpec::dequantize_float(q, *lo, *hi, *tolerance)))
        }
        (DeltaFieldSpec::OctahedralUnitVec3, _) => {
            let packed = r.read_bits(32)? as u32;
            Ok(DeltaValue::UnitVec3(oct_unpack_snorm16x2(packed)))
        }
        (DeltaFieldSpec::RawU32, _) => Ok(DeltaValue::RawU32(r.read_bits(32)? as u32)),
        (DeltaFieldSpec::SubStruct(fs), DeltaValue::SubStruct(pv)) => {
            Ok(DeltaValue::SubStruct(decode_struct_delta(fs, pv, r)?))
        }
        _ => Err(Error::internal("delta decode value/spec mismatch")),
    }
}

fn hash_field(h: &mut Sha256, f: &DeltaField) {
    h.update(f.name.as_bytes());
    h.update([0u8]);
    match &f.spec {
        DeltaFieldSpec::Bool => h.update(b"bool"),
        DeltaFieldSpec::Enum { variants } => {
            h.update(b"enum");
            h.update(variants.to_le_bytes());
        }
        DeltaFieldSpec::BoundedInt { lo, hi } => {
            h.update(b"int");
            h.update(lo.to_le_bytes());
            h.update(hi.to_le_bytes());
        }
        DeltaFieldSpec::QuantizedFloat { lo, hi, tolerance } => {
            h.update(b"qfloat");
            h.update(lo.to_bits().to_le_bytes());
            h.update(hi.to_bits().to_le_bytes());
            h.update(tolerance.to_bits().to_le_bytes());
        }
        DeltaFieldSpec::OctahedralUnitVec3 => h.update(b"oct3"),
        DeltaFieldSpec::RawU32 => h.update(b"u32"),
        DeltaFieldSpec::SubStruct(fs) => {
            h.update(b"struct{");
            for sf in fs {
                hash_field(h, sf);
            }
            h.update(b"}");
        }
    }
}

fn compute_pair_id(struct_name: &str, fields: &[DeltaField]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"wrela-delta-codec-v1:");
    h.update(struct_name.as_bytes());
    h.update([0u8]);
    for f in fields {
        hash_field(&mut h, f);
    }
    let out = h.finalize();
    let mut id = [0u8; 32];
    id.copy_from_slice(&out);
    id
}

/// Phase 11 (§18): Kinematic state of a replicated entity with compiler-derived SI velocity
/// upper bound (`max_speed_mps`, in `m/s`) and bounding radius (`radius_m`, in `m`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EntityKinematics {
    pub id: u32,
    pub pos: [f32; 3],
    pub vel: [f32; 3],
    pub max_speed_mps: f32,
    pub radius_m: f32,
}

/// Phase 11 (§18): Causal Light-Cone spatial interest volume combining observer reach,
/// SI velocity upper bounds, and replication horizon `dt_s`.
///
/// Any entity `e` whose minimum possible separation from the observer over `[0, dt_s]` exceeds
/// `0` is mathematically guaranteed NOT to causally interact with or enter the observer's
/// interaction cone during that interval and can be culled from server->client delta packets.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CausalLightCone {
    pub observer_pos: [f32; 3],
    pub observer_max_speed_mps: f32,
    pub interaction_radius_m: f32,
    pub horizon_dt_s: f32,
}

impl CausalLightCone {
    /// Returns `true` iff `e` can enter the observer's causal light-cone within `horizon_dt_s`.
    #[inline]
    pub fn may_interact(&self, e: &EntityKinematics) -> bool {
        let dx = e.pos[0] - self.observer_pos[0];
        let dy = e.pos[1] - self.observer_pos[1];
        let dz = e.pos[2] - self.observer_pos[2];
        let dist = (dx * dx + dy * dy + dz * dz).sqrt();
        let max_closing =
            (self.observer_max_speed_mps.max(0.0) + e.max_speed_mps.max(0.0)) * self.horizon_dt_s.max(0.0);
        let reach = self.interaction_radius_m.max(0.0) + e.radius_m.max(0.0) + max_closing;
        dist <= reach
    }

    /// Filters `entities` down to only those inside the causal light cone (zero false negatives).
    pub fn cull_interest(&self, entities: &[EntityKinematics]) -> Vec<u32> {
        entities.iter().filter(|e| self.may_interact(e)).map(|e| e.id).collect()
    }
}

/// Predictive dead-reckoning bound check: returns `true` when linear extrapolation
/// `pred = pos + vel * dt` stays within `tolerance_m` of `actual_pos`, allowing the server to
/// suppress redundant transform delta updates while guaranteeing bounded client error.
#[inline]
pub fn dead_reckon_within_bound(
    prev_pos: [f32; 3],
    prev_vel: [f32; 3],
    dt_s: f32,
    actual_pos: [f32; 3],
    tolerance_m: f32,
) -> bool {
    let px = prev_pos[0] + prev_vel[0] * dt_s;
    let py = prev_pos[1] + prev_vel[1] * dt_s;
    let pz = prev_pos[2] + prev_vel[2] * dt_s;
    let ex = actual_pos[0] - px;
    let ey = actual_pos[1] - py;
    let ez = actual_pos[2] - pz;
    ex * ex + ey * ey + ez * ez <= tolerance_m * tolerance_m
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_entity_schema() -> DeltaCodecSchema {
        DeltaCodecSchema::new(
            "SimEntityState",
            vec![
                DeltaField {
                    name: "transform".into(),
                    spec: DeltaFieldSpec::SubStruct(vec![
                        DeltaField {
                            name: "x".into(),
                            spec: DeltaFieldSpec::QuantizedFloat {
                                lo: -512.0,
                                hi: 512.0,
                                tolerance: 0.001,
                            },
                        },
                        DeltaField {
                            name: "y".into(),
                            spec: DeltaFieldSpec::QuantizedFloat {
                                lo: -128.0,
                                hi: 128.0,
                                tolerance: 0.001,
                            },
                        },
                        DeltaField {
                            name: "z".into(),
                            spec: DeltaFieldSpec::QuantizedFloat {
                                lo: -512.0,
                                hi: 512.0,
                                tolerance: 0.001,
                            },
                        },
                        DeltaField { name: "facing".into(), spec: DeltaFieldSpec::OctahedralUnitVec3 },
                    ]),
                },
                DeltaField {
                    name: "vitals".into(),
                    spec: DeltaFieldSpec::SubStruct(vec![
                        DeltaField {
                            name: "hp".into(),
                            spec: DeltaFieldSpec::BoundedInt { lo: 0, hi: 1000 },
                        },
                        DeltaField {
                            name: "stance".into(),
                            spec: DeltaFieldSpec::Enum { variants: 6 },
                        },
                        DeltaField { name: "grounded".into(), spec: DeltaFieldSpec::Bool },
                    ]),
                },
                DeltaField {
                    name: "equipment".into(),
                    spec: DeltaFieldSpec::SubStruct(vec![
                        DeltaField { name: "slot_a".into(), spec: DeltaFieldSpec::RawU32 },
                        DeltaField { name: "slot_b".into(), spec: DeltaFieldSpec::RawU32 },
                        DeltaField { name: "slot_c".into(), spec: DeltaFieldSpec::RawU32 },
                        DeltaField { name: "slot_d".into(), spec: DeltaFieldSpec::RawU32 },
                    ]),
                },
            ],
        )
    }

    #[test]
    fn round_trips_10k_simulation_ticks_within_tolerance_with_4x_compression_and_pair_id_parity() {
        let client_schema = test_entity_schema();
        let server_schema = test_entity_schema();
        assert_eq!(client_schema.pair_id, server_schema.pair_id, "client/server pair_id parity");

        // Verify exact bit width for [-512m, 512m] at 1mm tolerance (<= 20 bits).
        let x_bits = quantized_float_bits(-512.0, 512.0, 0.001);
        assert!((19..=20).contains(&x_bits), "got {x_bits} bits for 1024m @ 1mm");

        let raw_bytes = server_schema.raw_struct_bytes();
        assert!(raw_bytes >= 52);

        let mut prev = vec![
            DeltaValue::SubStruct(vec![
                DeltaValue::Float(0.0),
                DeltaValue::Float(1.0),
                DeltaValue::Float(0.0),
                DeltaValue::UnitVec3([0.0, 0.0, 1.0]),
            ]),
            DeltaValue::SubStruct(vec![
                DeltaValue::Int(1000),
                DeltaValue::Enum(0),
                DeltaValue::Bool(true),
            ]),
            DeltaValue::SubStruct(vec![
                DeltaValue::RawU32(101),
                DeltaValue::RawU32(202),
                DeltaValue::RawU32(303),
                DeltaValue::RawU32(404),
            ]),
        ];

        let mut rng = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let mut total_delta_bytes = 0usize;
        let ticks = 10_000usize;
        for t in 0..ticks {
            let mut next = prev.clone();
            // Sparse realistic tick: position moves every ~2 ticks, vitals change every ~20 ticks,
            // equipment changes every ~500 ticks (hierarchical 1-bit skip on unchanged sub-structs!).
            if (next_u64() & 1) == 0 {
                if let DeltaValue::SubStruct(ref mut tr) = next[0] {
                    let dx = ((next_u64() % 2001) as f32 - 1000.0) * 0.0005;
                    if let DeltaValue::Float(ref mut x) = tr[0] {
                        *x = (*x + dx).clamp(-510.0, 510.0);
                    }
                    if t % 16 == 0 {
                        let ang = (t as f32) * 0.13;
                        tr[3] = DeltaValue::UnitVec3([ang.cos(), 0.0, ang.sin()]);
                    }
                }
            }
            if t % 20 == 0
                && let DeltaValue::SubStruct(ref mut vit) = next[1]
            {
                vit[0] = DeltaValue::Int((next_u64() % 1001) as i64);
                vit[1] = DeltaValue::Enum((next_u64() % 6) as u32);
                vit[2] = DeltaValue::Bool((next_u64() & 1) == 0);
            }
            if t % 500 == 0
                && let DeltaValue::SubStruct(ref mut eq) = next[2]
            {
                eq[0] = DeltaValue::RawU32(next_u64() as u32);
            }

            let wire = server_schema.encode_delta(&prev, &next).expect("encode ok");
            total_delta_bytes += wire.len();
            let decoded = client_schema.decode_delta(&prev, &wire).expect("decode ok");

            // Assert tolerance bounds on every leaf!
            if let (DeltaValue::SubStruct(nt), DeltaValue::SubStruct(dt)) = (&next[0], &decoded[0])
            {
                for k in 0..3 {
                    if let (DeltaValue::Float(a), DeltaValue::Float(b)) = (&nt[k], &dt[k]) {
                        assert!(
                            (a - b).abs() <= 0.001 + 1e-5,
                            "tick {t} coord {k} error {} > 1mm",
                            (a - b).abs()
                        );
                    }
                }
                if let (DeltaValue::UnitVec3(a), DeltaValue::UnitVec3(b)) = (&nt[3], &dt[3]) {
                    let dot = a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
                    assert!(dot > 0.9999, "tick {t} facing dot {dot}");
                }
            }
            assert_eq!(next[1], decoded[1], "tick {t} vitals exact");
            assert_eq!(next[2], decoded[2], "tick {t} equipment exact");
            prev = decoded;
        }

        let total_raw_bytes = raw_bytes * ticks;
        let ratio = (total_raw_bytes as f64) / (total_delta_bytes as f64);
        assert!(
            ratio >= 4.0,
            "expected >= 4x delta compression across 10k ticks, got {ratio:.2}x ({total_delta_bytes} B vs {total_raw_bytes} B)"
        );
    }

    #[test]
    fn causal_light_cone_culling_never_misses_interactions_and_dead_reckoning_suppresses_steady_motion() {
        let cone = CausalLightCone {
            observer_pos: [0.0, 0.0, 0.0],
            observer_max_speed_mps: 12.0,
            interaction_radius_m: 40.0,
            horizon_dt_s: 0.5,
        };
        let entities = vec![
            // Nearby fighter: clearly inside cone.
            EntityKinematics { id: 1, pos: [15.0, 0.0, 0.0], vel: [-5.0, 0.0, 0.0], max_speed_mps: 10.0, radius_m: 1.0 },
            // Fast projectile at 65m moving toward observer at 60 m/s: reach = 40 + 0.5 + (12+60)*0.5 = 76.5m -> KEPT!
            EntityKinematics { id: 2, pos: [65.0, 0.0, 0.0], vel: [-60.0, 0.0, 0.0], max_speed_mps: 60.0, radius_m: 0.5 },
            // Distant pedestrian at 120m with max speed 8 m/s: reach = 40 + 1 + (12+8)*0.5 = 51m -> CULLED!
            EntityKinematics { id: 3, pos: [120.0, 0.0, 0.0], vel: [-8.0, 0.0, 0.0], max_speed_mps: 8.0, radius_m: 1.0 },
            // Distant building at 250m stationary -> CULLED!
            EntityKinematics { id: 4, pos: [0.0, 0.0, 250.0], vel: [0.0; 3], max_speed_mps: 0.0, radius_m: 8.0 },
        ];
        let kept = cone.cull_interest(&entities);
        assert_eq!(kept, vec![1, 2], "fast closing projectile kept, causally unreachable entities culled");

        // Dead-reckoning suppresses updates during steady motion and triggers immediately on turn.
        assert!(dead_reckon_within_bound([10.0, 0.0, 0.0], [4.0, 0.0, 0.0], 0.05, [10.2, 0.0, 0.0], 0.01));
        assert!(!dead_reckon_within_bound([10.0, 0.0, 0.0], [4.0, 0.0, 0.0], 0.05, [10.2, 0.25, 0.0], 0.01));
    }
}
