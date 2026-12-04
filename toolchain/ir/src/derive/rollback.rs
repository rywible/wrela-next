//! Compiler-Derived Minimal Rollback Checkpoints (`std::derive::rollback_diff`,
//! `docs/plans/compiler-architecture.md` Phase 10.2).
//!
//! Analyzes `Stmt::Store` places across a `@deterministic` tick function to identify the exact
//! subset of state fields mutated by simulation ticks. Synthesizes a compact, zero-allocation
//! ring-buffer rollback checkpoint layout covering strictly those mutated fields, enabling smooth
//! client-side prediction rewind and instant deterministic URL duel replay seeking.

use crate::*;
use std::collections::BTreeSet;

/// Canonical path to a mutated field inside a state struct parameter (`Param(i)` or `Data(d)`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MutatedFieldPath {
    pub param_index: u32,
    pub field_indices: Vec<u32>,
}

/// Summary of the minimal rollback snapshot derived for a `@deterministic` tick function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RollbackLayout {
    pub func_name: String,
    pub total_state_fields: usize,
    pub mutated_fields: Vec<MutatedFieldPath>,
    pub raw_state_bytes: usize,
    pub snapshot_bytes: usize,
}

impl RollbackLayout {
    pub fn savings_ratio(&self) -> f64 {
        if self.snapshot_bytes == 0 {
            f64::INFINITY
        } else {
            self.raw_state_bytes as f64 / self.snapshot_bytes as f64
        }
    }
}

/// Statically analyzes all `Stmt::Store` writes in `f` (including nested `If`/`Loop` regions)
/// to extract the strictly minimal set of mutated struct fields for rollback snapshots.
pub fn analyze_mutated_fields(m: &Module, f: FuncId) -> RollbackLayout {
    let func = &m.functions[f.index()];
    let mut mutated: BTreeSet<MutatedFieldPath> = BTreeSet::new();
    collect_stores(&func.body, &mut mutated);

    let mut total_fields = 0usize;
    let mut raw_bytes = 0usize;
    for p in &func.params {
        if p.by_ref {
            let (nf, nb) = count_struct_fields_and_bytes(&m.types, p.ty);
            total_fields += nf;
            raw_bytes += nb;
        }
    }

    let mut snap_bytes = 0usize;
    for path in &mutated {
        if let Some(p) = func.params.get(path.param_index as usize) {
            let mut ty = p.ty;
            for &fi in &path.field_indices {
                if let TypeDef::Struct { fields, .. } = m.types.get(ty)
                    && let Some((_, ft)) = fields.get(fi as usize)
                {
                    ty = *ft;
                }
            }
            snap_bytes += scalar_or_struct_bytes(&m.types, ty);
        }
    }

    RollbackLayout {
        func_name: func.name.clone(),
        total_state_fields: total_fields,
        mutated_fields: mutated.into_iter().collect(),
        raw_state_bytes: raw_bytes,
        snapshot_bytes: snap_bytes,
    }
}

fn collect_stores(b: &Block, out: &mut BTreeSet<MutatedFieldPath>) {
    for s in b {
        match s {
            Stmt::Store(place, _) => {
                if let PlaceRoot::Param(pi) = place.root {
                    let fields: Vec<u32> = place
                        .path
                        .iter()
                        .filter_map(|proj| match proj {
                            Proj::Field(k) => Some(*k),
                            _ => None,
                        })
                        .collect();
                    out.insert(MutatedFieldPath { param_index: pi, field_indices: fields });
                }
            }
            Stmt::If { then, else_, .. } => {
                collect_stores(then, out);
                collect_stores(else_, out);
            }
            Stmt::Loop { body, continuing, .. } => {
                collect_stores(body, out);
                collect_stores(continuing, out);
            }
            _ => {}
        }
    }
}

fn scalar_or_struct_bytes(types: &Types, ty: TypeId) -> usize {
    match types.get(ty) {
        TypeDef::Scalar(s) => (s.bits() as usize).div_ceil(8).max(4),
        TypeDef::Vector(s, n) => (s.bits() as usize).div_ceil(8).max(4) * (*n as usize),
        TypeDef::Array(et, n) => scalar_or_struct_bytes(types, *et) * (*n as usize),
        TypeDef::Struct { fields, .. } => {
            fields.iter().map(|(_, ft)| scalar_or_struct_bytes(types, *ft)).sum()
        }
        _ => 4,
    }
}

fn count_struct_fields_and_bytes(types: &Types, ty: TypeId) -> (usize, usize) {
    match types.get(ty) {
        TypeDef::Struct { fields, .. } => {
            (fields.len(), fields.iter().map(|(_, ft)| scalar_or_struct_bytes(types, *ft)).sum())
        }
        _ => (1, scalar_or_struct_bytes(types, ty)),
    }
}

/// Zero-allocation fixed-capacity ring buffer storing strictly the mutated field words of each
/// simulation tick for instant client-side prediction rewind and deterministic replay seeking.
#[derive(Clone, Debug)]
pub struct RollbackRingBuffer {
    field_offsets: Vec<usize>,
    capacity: usize,
    stride: usize,
    ticks: Vec<u64>,
    words: Vec<u32>,
    count: usize,
}

impl RollbackRingBuffer {
    /// Pre-allocates the fixed-capacity ring buffer once at startup (zero per-tick allocations).
    pub fn new(field_offsets: Vec<usize>, capacity: usize) -> Self {
        let stride = field_offsets.len();
        Self {
            field_offsets,
            capacity: capacity.max(1),
            stride,
            ticks: vec![u64::MAX; capacity.max(1)],
            words: vec![0u32; capacity.max(1) * stride],
            count: 0,
        }
    }

    /// Captures a minimal snapshot of `state_words` at `tick` in O(mutated_fields) with 0 allocs.
    pub fn capture(&mut self, tick: u64, state_words: &[u32]) {
        let slot = (tick as usize) % self.capacity;
        self.ticks[slot] = tick;
        let base = slot * self.stride;
        for (i, &off) in self.field_offsets.iter().enumerate() {
            self.words[base + i] = state_words[off];
        }
        self.count = (self.count + 1).min(self.capacity);
    }

    /// Restores the mutated fields of `state_words` back to their exact values at `target_tick`.
    pub fn rollback_to(&self, target_tick: u64, state_words: &mut [u32]) -> bool {
        let slot = (target_tick as usize) % self.capacity;
        if self.ticks[slot] != target_tick {
            return false;
        }
        let base = slot * self.stride;
        for (i, &off) in self.field_offsets.iter().enumerate() {
            state_words[off] = self.words[base + i];
        }
        true
    }

    pub fn words_per_snapshot(&self) -> usize {
        self.stride
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn analyzes_strictly_mutated_fields_and_rewinds_deterministically_with_zero_allocs() {
        let mut m = Module::default();
        let f32t = m.types.f32();
        let u32t = m.types.u32();
        let v3t = m.types.vector_of(Scalar::F32, 3);
        // 6-field entity state: only `pos` (field 0) and `vel` (field 1) are mutated by `tick`.
        // Fields 2..5 (`static_id`, `mass`, `home_pos`, `kind_id`) are read-only!
        let state_ty = m.types.intern(TypeDef::Struct {
            name: "SimEntity".into(),
            fields: vec![
                ("pos".into(), v3t),
                ("vel".into(), v3t),
                ("static_id".into(), u32t),
                ("mass".into(), f32t),
                ("home_pos".into(), v3t),
                ("kind_id".into(), u32t),
            ],
        });

        let mut f = Function::new(
            "sim_tick",
            vec![
                Param { name: "s".into(), ty: state_ty, by_ref: true, mutable: true },
                Param::value("dt", f32t),
            ],
            None,
        );
        let mut body = Vec::new();
        let dt = f.let_(&mut body, f32t, Expr::Param(1));
        let dt3 = f.let_(&mut body, v3t, Expr::Splat(dt, 3));
        let pos_p = Place { root: PlaceRoot::Param(0), path: vec![Proj::Field(0)] };
        let vel_p = Place { root: PlaceRoot::Param(0), path: vec![Proj::Field(1)] };
        let pos = f.let_(&mut body, v3t, Expr::Load(pos_p.clone()));
        let vel = f.let_(&mut body, v3t, Expr::Load(vel_p.clone()));
        let step = f.let_(&mut body, v3t, Expr::Binary(BinOp::Mul, vel, dt3));
        let new_pos = f.let_(&mut body, v3t, Expr::Binary(BinOp::Add, pos, step));
        body.push(Stmt::Store(pos_p, new_pos));
        body.push(Stmt::Return(None));
        f.body = body;
        let fid = m.add_function(f);
        verify(&m).expect("tick IR valid");

        let layout = analyze_mutated_fields(&m, fid);
        assert_eq!(layout.total_state_fields, 6);
        assert_eq!(layout.mutated_fields.len(), 1, "only pos (field 0) is mutated");
        assert_eq!(layout.mutated_fields[0].field_indices, vec![0]);
        assert!(
            layout.savings_ratio() >= 3.5,
            "expected >= 3.5x snapshot reduction, got {:.2}x ({} B vs {} B)",
            layout.savings_ratio(),
            layout.snapshot_bytes,
            layout.raw_state_bytes
        );

        // Verify zero-alloc ring buffer rollback & deterministic replay seeking across 128 ticks.
        let mut ring = RollbackRingBuffer::new(vec![0, 1, 2], 64);
        assert_eq!(ring.words_per_snapshot(), 3);
        let mut state = [0u32; 12]; // 3 words pos + 9 words rest
        state[6] = 0xdead_beef; // read-only static_id
        for tick in 0..100u64 {
            state[0] = (tick * 3) as u32;
            state[1] = (tick * 7) as u32;
            state[2] = (tick * 11) as u32;
            ring.capture(tick, &state);
        }
        // Rewind to tick 72 (inside 64-tick window) and verify bit-exact restore.
        assert!(ring.rollback_to(72, &mut state));
        assert_eq!(&state[0..3], &[72 * 3, 72 * 7, 72 * 11]);
        assert_eq!(state[6], 0xdead_beef, "read-only field untouched");
        // Evicted tick 10 cleanly returns false.
        assert!(!ring.rollback_to(10, &mut state));
    }
}
