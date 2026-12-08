# Red-Team Audit Log: `Wrela/Spec/Epoch2/CryptoWreel.lean`

- Round 1 (Independent Fresh-Context Red-Team Auditors #1 & #2):
  - Upgraded to streaming `decU32LE` / tail-recursive `takeExactTail` / domain-separated `"WRELA-WREEL-V2"`, full 8-byte `wasmV1Header` (`\0asm\1\0\0\0`), 4-byte `mdtBytes` alignment, `BrickTapeHeader.valid` (`0 < wordLen ≤ 768`, `Nat` overflow-free `SandboxContained`), and `WireTag`/`WirePacket` framing.
  - Added universal `serializeMatches` & `parseMatches` bindings in `VerifiedCryptoWreelV2`.
- Round 2 (Independent Fresh-Context Re-Auditors #1 & #2):
  - Re-Auditor #1: `PASS (0 exploits)`.
  - Fixed Re-Auditor #2's P0 small-order Ed25519 torsion & lookup-table stub findings by embedding Pure-Kernel FIPS 180-4 `specSha256` / `specSha512` and strict RFC 8032 `specEd25519Verify` (enforcing canonical `S < L` and rejecting all 8 small-order torsion points via `edIsSmallOrder` / `8 * P = O`), universally pinning `sha256Matches` and `ed25519Matches`, and upgrading `witness_reject_wreel_v2_forged_sig` to exercise signature-only rejection on matching digest.
- Round 3 (Independent Fresh-Context Final Auditors A & B):
  - Both auditors independently verified every SHA-256/SHA-512 constant, Ed25519 curve parameter, RFC 8032 Vectors 1 & 2, torsion rejection (`zero32`, `edIdentityPub`), container framing bijectivity, and non-vacuity with 0 P0 / 0 P1 exploits.

REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Auditor A
REVIEWER_SIGNOFF: PASS (0 exploits) — Independent Red-Team Final Auditor B
