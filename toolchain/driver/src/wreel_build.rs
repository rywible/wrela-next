//! Pure Wrela `.wreel` Bundle Emission & `DECK` Execution (`docs/plans/tape-native-architecture.md` Stage 2).
//!
//! Compiles lowered `wrela_ir::Module` functions through dual RVSDG IR (`FluxIR` + `PhaseIR`)
//! into an Ed25519-signed `.wreel` bundle, verifies it via `wrela_deck::verify_signed_wreel`,
//! and runs compiled `PHASE` exports on `wrela_deck::phase_vm::DeckRuntime`.

use wrela_deck::ed25519::public_key_from_seed;
use wrela_deck::{sign_wreel, verify_signed_wreel};
use wrela_ir::wreel_emit::{WreelBuildReport, emit_wreel_bundle};
use wrela_isa::wreel::WreelBundle;
use wrela_lower::{Lowered, Roots};
use wrela_sema::Checked;

/// Like `Roots::every_fn`, restricted to functions declared in the target program package itself.
pub fn roots_every_program_fn(checked: &Checked) -> Roots {
    let p = &checked.program;
    let mut roots = Roots::of(checked);
    for (i, f) in p.fns.iter().enumerate() {
        let id = wrela_sema::ty::FnId(i as u32);
        if p.package_of(f.module).kind == wrela_sema::defs::PackageKind::Program
            && checked.mir.contains_key(&id)
            && !matches!(f.owner, wrela_sema::defs::FnOwner::Const(_))
            && p.fn_all_generics(id).is_empty()
            && f.attrs.entry.is_none()
            && f.attrs.gpu.is_none()
            && !f.attrs.intrinsic
            && !f.params.iter().any(|ps| wrela_sema::mir::is_callable(&p.types, ps.ty))
            && !roots.exports.contains(&id)
        {
            roots.also.push(id);
        }
    }
    roots
}

/// Deterministic development Ed25519 seed used when `WRELA_WREEL_SEED_HEX` is not supplied.
const DEV_SIGNING_SEED: [u8; 32] = [
    0x57, 0x52, 0x45, 0x4C, 0x41, 0x5F, 0x44, 0x45,
    0x43, 0x4B, 0x5F, 0x57, 0x52, 0x45, 0x45, 0x4C,
    0x32, 0x30, 0x32, 0x36, 0x5F, 0x54, 0x41, 0x50,
    0x45, 0x5F, 0x4E, 0x41, 0x54, 0x49, 0x56, 0x45,
];

/// Emits a signed `bundle.wreel` + `bundle.wreel.json` report from a lowered program.
pub fn emit_wreel_files(lowered: &Lowered) -> (Vec<(String, Vec<u8>)>, WreelBuildReport) {
    let (mut bundle, mut report) = emit_wreel_bundle(&lowered.cpu);

    // Also harvest compiled `FLUX`, `PHASE`, and `DATA` items from lowered GPU pipelines,
    // deduplicating globally by 128-bit `CONTENT_TABLE` digest so shared LUTs/helpers appear once.
    let mut global_dedup: std::collections::HashMap<(u8, [u8; 16]), u16> = bundle
        .content_table
        .iter()
        .map(|ce| ((ce.kind as u8, ce.digest128), ce.index))
        .collect();
    for pipe in &lowered.pipelines {
        let (pb, pr) = emit_wreel_bundle(&pipe.module);
        if !pb.content_table.is_empty() {
            bundle.flux_cap_mask |= pb.flux_cap_mask;
            bundle.phase_cap_mask |= pb.phase_cap_mask;
            let mut idx_map = std::collections::HashMap::with_capacity(pb.content_table.len());
            for mut ce in pb.content_table {
                let old_idx = ce.index;
                let key = (ce.kind as u8, ce.digest128);
                if let Some(&existing) = global_dedup.get(&key) {
                    idx_map.insert(old_idx, existing);
                    continue;
                }
                let start = ce.byte_offset as usize;
                let end = start.saturating_add(ce.byte_len as usize);
                let new_off = match ce.kind {
                    wrela_isa::wreel::ContentKind::FluxSubtape => {
                        let Some(slice) = pb.flux_section.get(start..end) else { continue };
                        let off = bundle.flux_section.len() as u32;
                        bundle.flux_section.extend_from_slice(slice);
                        off
                    }
                    wrela_isa::wreel::ContentKind::PhaseFunc => {
                        let Some(slice) = pb.phase_section.get(start..end) else { continue };
                        let off = bundle.phase_section.len() as u32;
                        bundle.phase_section.extend_from_slice(slice);
                        off
                    }
                    wrela_isa::wreel::ContentKind::DataBlob => {
                        let Some(slice) = pb.data_section.get(start..end) else { continue };
                        let off = bundle.data_section.len() as u32;
                        bundle.data_section.extend_from_slice(slice);
                        off
                    }
                };
                ce.byte_offset = new_off;
                let new_idx = bundle.content_table.len() as u16;
                ce.index = new_idx;
                global_dedup.insert(key, new_idx);
                idx_map.insert(old_idx, new_idx);
                bundle.content_table.push(ce);
            }
            for mut ex in pb.exports {
                if let Some(&mapped) = idx_map.get(&ex.index) {
                    ex.index = mapped;
                    bundle.exports.push(ex);
                }
            }
            report.flux_fns += pr.flux_fns;
            report.phase_fns += pr.phase_fns;
            report.cache_hits += pr.cache_hits;
            report.cache_misses += pr.cache_misses;
        }
    }

    let pk = public_key_from_seed(&DEV_SIGNING_SEED);
    let signed_bytes = sign_wreel(&mut bundle, &DEV_SIGNING_SEED);
    let verified: WreelBundle =
        verify_signed_wreel(&signed_bytes, &pk).expect("freshly signed .wreel must verify");
    report.dedup_entries = verified.content_table.len();
    report.bundle_bytes = signed_bytes.len();

    let meta_json = format!(
        "{{\n  \"format\": \"wreel\",\n  \"version\": 1,\n  \"bundle_bytes\": {},\n  \"flux_fns\": {},\n  \"phase_fns\": {},\n  \"dedup_entries\": {},\n  \"cache_hits\": {},\n  \"cache_misses\": {},\n  \"exports\": {},\n  \"ed25519_verified\": true\n}}\n",
        report.bundle_bytes,
        report.flux_fns,
        report.phase_fns,
        report.dedup_entries,
        report.cache_hits,
        report.cache_misses,
        verified.exports.len(),
    );

    let files = vec![
        ("bundle.wreel".to_string(), signed_bytes),
        ("bundle.wreel.json".to_string(), meta_json.into_bytes()),
    ];
    (files, report)
}
