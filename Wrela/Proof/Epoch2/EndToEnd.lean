/-
Epoch 2 End-to-End Unified `.wrela` → `.wreel` v2 → V8 AOT WASM & Dawn `FluxV2` Pixel
Refinement Proof (`Wrela.Proof.Epoch2.EndToEnd`).

Pure-Kernel Tier (zero `bv_decide`, `0` sorry, `0` custom axioms).
Proves `verifiedEpoch2EndToEnd_runtime : VerifiedEpoch2EndToEnd runtimeEpoch2StackImpl` (`15/15`),
binding ALL 14 Epoch 2 verified subsystem witnesses, universal RFC 8032 Ed25519 signing,
phase-ordered upload-disjoint W^X-isolated causally-connected 5-command GPU ring chains,
full 64-byte cache-line `SimRollback.foldHash` AOT WASM execution refinement, and both
independent parametric live geometry (`4`-scale macroscopic family across all 24 ordered pairs)
and rule sensitivity laws directly to production `Wrela.Impl.Frontend.EndToEndV2.runtimeEpoch2StackImpl`.
-/

import Wrela.Spec.Epoch2.EndToEnd
import Wrela.Impl.Frontend.EndToEndV2
import Wrela.Proof.Epoch2.ApproxConst
import Wrela.Proof.Epoch2.FluxV2Isa
import Wrela.Proof.Epoch2.CryptoWreel
import Wrela.Proof.Epoch2.SimRollback
import Wrela.Proof.Epoch2.AudioRing
import Wrela.Proof.Epoch2.WasmSemantics
import Wrela.Proof.Epoch2.DeckWasm
import Wrela.Proof.Epoch2.WgslVm
import Wrela.Proof.Epoch2.WgslSemantics
import Wrela.Proof.Epoch2.GpuRing
import Wrela.Proof.Epoch2.Certifier
import Wrela.Proof.Epoch2.CompilerTV
import Wrela.Proof.Epoch2.FrontendSema
import Wrela.Proof.Epoch2.Ed25519Group
import Wrela.Proof.Epoch2.Ed25519Sign
import Wrela.Proof.Epoch2.LowerCpuAot
import Wrela.Proof.Epoch2.LowerGpuWords
import Wrela.Proof.Epoch2.LowerRefinement
import Wrela.Proof.AotWasmRefinement

namespace Wrela.Proof.Epoch2.EndToEnd

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.AudioRing
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Spec.Epoch2.WgslVm
open Wrela.Spec.Epoch2.WgslSemantics
open Wrela.Spec.Epoch2.GpuRing
open Wrela.Spec.Epoch2.Certifier
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Spec.Epoch2.FrontendSema
open Wrela.Spec.Epoch2.LowerRefinement
open Wrela.Spec.Epoch2.EndToEnd
open Wrela.Impl.Crypto.Ed25519
open Wrela.Impl.Deck.EmitAotWasm
open Wrela.Impl.Wgsl.EmitFluxVm
open Wrela.Impl.Ir.HblTile
open Wrela.Impl.Frontend.LowerV2
open Wrela.Impl.Frontend.EndToEndV2
open Wrela.Proof.Epoch2.ApproxConst
open Wrela.Proof.Epoch2.FluxV2Isa
open Wrela.Proof.Epoch2.CryptoWreel
open Wrela.Proof.Epoch2.SimRollback
open Wrela.Proof.Epoch2.AudioRing
open Wrela.Proof.Epoch2.WasmSemantics
open Wrela.Proof.Epoch2.DeckWasm
open Wrela.Proof.Epoch2.WgslVm
open Wrela.Proof.Epoch2.WgslSemantics
open Wrela.Proof.Epoch2.GpuRing
open Wrela.Proof.Epoch2.Certifier
open Wrela.Proof.Epoch2.CompilerTV
open Wrela.Proof.Epoch2.FrontendSema
open Wrela.Proof.Epoch2.Ed25519Group
open Wrela.Proof.Epoch2.Ed25519Sign
open Wrela.Proof.Epoch2.LowerCpuAot
open Wrela.Proof.Epoch2.LowerGpuWords
open Wrela.Proof.Epoch2.LowerRefinement

-- ============================================================================
-- Section 1: GPU Ring Chain & Full Certification Proofs
-- ============================================================================

private theorem wgslSuiteValid_epoch2 :
    passSuiteValid (allEpoch2WgslAsts.map fun m => m.desc) = true ∧
    allEpoch2WgslAsts.all WgslModuleAst.valid = true := by
  decide

private theorem ringCmds_all_valid (n : Nat) (hGe : 8 ≤ n) (hLe : n ≤ 3072) (hMod4 : n % 4 = 0) :
    let tapeBytes := BitVec.ofNat 32 n
    let hdrBytes  := BitVec.ofNat 32 8
    let cmds : List RingCmd :=
      [ { op := .uploadFluxV2Tape,   pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := 0#32,      sizeOrX := tapeBytes, dimY := 0#32, dimZ := 0#32 },
        { op := .uploadBrickHeaders, pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := tapeBytes, sizeOrX := hdrBytes,  dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect,   pass := .traceVm,    srcSlab := 0#32, dstSlab := 2#32, offset := 0#32,      sizeOrX := 0#32,      dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect,   pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32,     sizeOrX := 0#32,      dimY := 0#32, dimZ := 0#32 },
        { op := .presentFrame,       pass := .present,    srcSlab := 4#32, dstSlab := 5#32, offset := 0#32,      sizeOrX := 0#32,      dimY := 0#32, dimZ := 0#32 } ]
    cmds.all RingCmd.valid = true ∧
    ringStreamValid cmds = true ∧
    ringPhaseOrdered cmds = true ∧
    uploadRangesDisjoint cmds = true ∧
    uploadedSlabsIsolated .traceVm cmds = true ∧
    ringCausalDataflow .traceVm cmds = true := by
  have hToNat : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hCmd0 : RingCmd.valid
      ({ op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
         offset := 0#32, sizeOrX := BitVec.ofNat 32 n, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold RingCmd.valid RingCmd.slabAccessBytes
    simp only [hToNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add,
      show 0 < n by omega,
      show n ≤ WgslPassTag.traceVm.maxProgOps * 4 by unfold WgslPassTag.maxProgOps maxTraceVmProgOps; omega,
      show n ≤ maxStorageBufferBytes by unfold maxStorageBufferBytes; omega,
      show n % 4 = 0 from hMod4,
      show WgslPassTag.traceVm.isVmPass = true by decide,
      show (9#32 != 0#32) = true by decide,
      decide_true, Bool.and_self]
    rfl
  have hCmd1 : RingCmd.valid
      ({ op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
         offset := BitVec.ofNat 32 n, sizeOrX := BitVec.ofNat 32 8, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold RingCmd.valid RingCmd.slabAccessBytes
    simp only [hToNat, BitVec.toNat_ofNat,
      show 8 % 2 ^ 32 = 8 by decide,
      show (8 : Nat) > 0 by decide,
      show n + 8 ≤ maxStorageBufferBytes by unfold maxStorageBufferBytes; omega,
      show n % 4 = 0 from hMod4,
      show (8 : Nat) % 8 = 0 by decide,
      show WgslPassTag.traceVm.isVmPass = true by decide,
      show (9#32 != 0#32) = true by decide,
      decide_true, Bool.and_self]
    rfl
  have hCmd2 : RingCmd.valid
      ({ op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
         offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by decide
  have hCmd3 : RingCmd.valid
      ({ op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32,
         offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by decide
  have hCmd4 : RingCmd.valid
      ({ op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32,
         offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by decide
  have hAllValid : [
      { op := .uploadFluxV2Tape,   pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := 0#32,              sizeOrX := BitVec.ofNat 32 n, dimY := 0#32, dimZ := 0#32 },
      { op := .uploadBrickHeaders, pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := BitVec.ofNat 32 n, sizeOrX := BitVec.ofNat 32 8, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .traceVm,    srcSlab := 0#32, dstSlab := 2#32, offset := 0#32,              sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32,             sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame,       pass := .present,    srcSlab := 4#32, dstSlab := 5#32, offset := 0#32,              sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 }
    ].all RingCmd.valid = true := by
    simp only [List.all_cons, List.all_nil, hCmd0, hCmd1, hCmd2, hCmd3, hCmd4, Bool.and_self]
  have hDisj : uploadRangesDisjoint [
      { op := .uploadFluxV2Tape,   pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := 0#32,              sizeOrX := BitVec.ofNat 32 n, dimY := 0#32, dimZ := 0#32 },
      { op := .uploadBrickHeaders, pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := BitVec.ofNat 32 n, sizeOrX := BitVec.ofNat 32 8, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .traceVm,    srcSlab := 0#32, dstSlab := 2#32, offset := 0#32,              sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32,             sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame,       pass := .present,    srcSlab := 4#32, dstSlab := 5#32, offset := 0#32,              sizeOrX := 0#32,              dimY := 0#32, dimZ := 0#32 }
    ] = true := by
    unfold uploadRangesDisjoint
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    repeat (any_goals apply And.intro)
    all_goals (first | rfl | (change decide (0 + (BitVec.ofNat 32 n).toNat ≤ (BitVec.ofNat 32 n).toNat ||
      (BitVec.ofNat 32 n).toNat + (8#32).toNat ≤ 0) = true; simp [hToNat]))
  refine ⟨hAllValid, ?_, rfl, hDisj, rfl, rfl⟩
  unfold ringStreamValid
  rw [hAllValid]
  rfl

private theorem ringCmds_coherent_and_wired (b : WreelV2Bundle)
    (hFluxGe : 8 ≤ b.fluxV2Bytes.length) (hFluxLe : b.fluxV2Bytes.length ≤ 3072)
    (hHdrLen : b.brickHdrBytes.length = 8) (hMdtEmpty : b.mdtBytes = []) :
    let cmds :=
      [ { op := .uploadFluxV2Tape,   pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := 0#32,                              sizeOrX := BitVec.ofNat 32 b.fluxV2Bytes.length,   dimY := 0#32, dimZ := 0#32 },
        { op := .uploadBrickHeaders, pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := BitVec.ofNat 32 b.fluxV2Bytes.length, sizeOrX := BitVec.ofNat 32 b.brickHdrBytes.length, dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect,   pass := .traceVm,    srcSlab := 0#32, dstSlab := 2#32, offset := 0#32,                              sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 },
        { op := .dispatchIndirect,   pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32,                             sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 },
        { op := .presentFrame,       pass := .present,    srcSlab := 4#32, dstSlab := 5#32, offset := 0#32,                              sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 } ]
    ringHasWiredUploadAndDispatch .traceVm b cmds = true ∧
    cmds.all (ringCmdCoherent .traceVm b allEpoch2WgslAsts) = true := by
  have hToNatF : (BitVec.ofNat 32 b.fluxV2Bytes.length).toNat = b.fluxV2Bytes.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hToNatH : (BitVec.ofNat 32 b.brickHdrBytes.length).toNat = 8 := by
    rw [hHdrLen]; decide
  have hWired : ringHasWiredUploadAndDispatch .traceVm b [
      { op := .uploadFluxV2Tape,   pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := 0#32,                              sizeOrX := BitVec.ofNat 32 b.fluxV2Bytes.length,   dimY := 0#32, dimZ := 0#32 },
      { op := .uploadBrickHeaders, pass := .traceVm,    srcSlab := 9#32, dstSlab := 0#32, offset := BitVec.ofNat 32 b.fluxV2Bytes.length, sizeOrX := BitVec.ofNat 32 b.brickHdrBytes.length, dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .traceVm,    srcSlab := 0#32, dstSlab := 2#32, offset := 0#32,                              sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 },
      { op := .dispatchIndirect,   pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32, offset := 16#32,                             sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 },
      { op := .presentFrame,       pass := .present,    srcSlab := 4#32, dstSlab := 5#32, offset := 0#32,                              sizeOrX := 0#32,                                   dimY := 0#32, dimZ := 0#32 }
    ] = true := by
    unfold ringHasWiredUploadAndDispatch
    simp only [hMdtEmpty, List.isEmpty_nil, Bool.true_or]
    change (true && (true && (b.brickCount.toNat == 0 || true) && true && true)) = true
    simp only [Bool.or_true]
    rfl
  have hWProt0 : allEpoch2WgslAsts.all (fun m => !m.desc.writeSlabs.contains 0) = true := by decide
  let traceMod : WgslModuleAst := canonicalWgslAst (canonicalEpoch2PassSuite[1]'(by decide))
  have hTraceMem : traceMod ∈ allEpoch2WgslAsts := by
    simp [traceMod, allEpoch2WgslAsts, allEpoch2PassDescs, canonicalEpoch2PassSuite]
  have hTraceInfo : traceMod.desc.pass = .traceVm ∧
      traceMod.desc.readSlabs.contains 0 = true ∧
      traceMod.desc.maxBufBytes = 134217728 := by decide
  have hC0 : ringCmdCoherent .traceVm b allEpoch2WgslAsts
      ({ op := .uploadFluxV2Tape, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
         offset := 0#32, sizeOrX := BitVec.ofNat 32 b.fluxV2Bytes.length, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold ringCmdCoherent RingCmd.slabAccessBytes
    simp only [hToNatF, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, beq_self_eq_true, hWProt0,
      show (WgslPassTag.traceVm == WgslPassTag.traceVm) = true from rfl, Bool.true_and]
    rw [List.any_eq_true]
    refine ⟨traceMod, hTraceMem, ?_⟩
    simp only [hTraceInfo.1, hTraceInfo.2.1, hTraceInfo.2.2,
      show b.fluxV2Bytes.length ≤ 134217728 by omega, decide_true]
    rfl
  have hC1 : ringCmdCoherent .traceVm b allEpoch2WgslAsts
      ({ op := .uploadBrickHeaders, pass := .traceVm, srcSlab := 9#32, dstSlab := 0#32,
         offset := BitVec.ofNat 32 b.fluxV2Bytes.length, sizeOrX := BitVec.ofNat 32 b.brickHdrBytes.length, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold ringCmdCoherent RingCmd.slabAccessBytes
    simp only [hToNatF, hHdrLen, BitVec.toNat_ofNat, Nat.zero_mod, beq_self_eq_true, hWProt0,
      show (WgslPassTag.traceVm == WgslPassTag.traceVm) = true from rfl,
      show 8 % 2 ^ 32 = 8 by decide, Bool.true_and]
    rw [List.any_eq_true]
    refine ⟨traceMod, hTraceMem, ?_⟩
    simp only [hTraceInfo.1, hTraceInfo.2.1, hTraceInfo.2.2,
      show b.fluxV2Bytes.length + 8 ≤ 134217728 by omega, decide_true]
    rfl
  have hC2 : ringCmdCoherent .traceVm b allEpoch2WgslAsts
      ({ op := .dispatchIndirect, pass := .traceVm, srcSlab := 0#32, dstSlab := 2#32,
         offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold ringCmdCoherent; dsimp only; decide
  have hC3 : ringCmdCoherent .traceVm b allEpoch2WgslAsts
      ({ op := .dispatchIndirect, pass := .lightingVm, srcSlab := 2#32, dstSlab := 4#32,
         offset := 16#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold ringCmdCoherent; dsimp only; decide
  have hC4 : ringCmdCoherent .traceVm b allEpoch2WgslAsts
      ({ op := .presentFrame, pass := .present, srcSlab := 4#32, dstSlab := 5#32,
         offset := 0#32, sizeOrX := 0#32, dimY := 0#32, dimZ := 0#32 } : RingCmd) = true := by
    unfold ringCmdCoherent; dsimp only; decide
  refine ⟨hWired, ?_⟩
  simp only [List.all_cons, List.all_nil, hC0, hC1, hC2, hC3, hC4, Bool.and_self]

theorem lowerModuleV2_certifiesFull (m : WrelaModuleAst) (a : LoweredArtifactV2)
    (hLow : lowerModuleV2 m = some a) :
    runtimeCertifierV2Impl.certify {
      pubKey := buildEd25519Pub
      wreelBytes := serializeWreelV2 a.bundle
      pass := a.pass
      rawCert := a.rawCert
      maxWcet := a.maxWcet
      fluxRegion := a.fluxRegion
      wgslModules := allEpoch2WgslAsts
      ringCmds := mkEpoch2RingCmds a
    } = true := by
  have hVal := lowerModuleV2_valid m a hLow
  unfold LoweredArtifactV2.valid at hVal
  simp only [Bool.and_eq_true] at hVal
  rcases hVal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIsVm, hWF⟩, hWire⟩, hWcet⟩, hCap⟩, hAot⟩, hNotEmpty⟩, _⟩, hFluxEq⟩, hDataEq⟩, hReg⟩, hStr⟩, hBrk⟩, hMdt⟩, hSlots⟩
  have hParse := parseWreelV2_serializeWreelV2 a.bundle hWF
  have hShape : a.pass = .traceVm ∧
      a.bundle.fluxV2Bytes = encodeWordsLE (compileFieldFnToFluxV2 m) ∧
      a.bundle.brickHdrBytes.length = 8 ∧
      a.bundle.mdtBytes = [] ∧
      a.bundle.sha256Digest = specSha256 (wreelV2SigningPayload a.bundle) ∧
      a.bundle.ed25519Sig = signWithBuildKey (wreelV2SigningPayload a.bundle) := by
    unfold lowerModuleV2 at hLow
    split at hLow
    · cases hLow
    · simp only [Option.some.injEq] at hLow
      subst hLow
      refine ⟨rfl, rfl, by simp [encU32LE], rfl, ?_, ?_⟩
      · exact congrArg specSha256 rfl
      · dsimp only; apply congrArg signWithBuildKey; rfl
  rcases hShape with ⟨hPass, hFluxB, hHdrLen8, hMdtEmpty, hDigEq, hSigEq⟩
  rcases compileFieldFnToFluxV2_valid m with ⟨hWsGe2, hWsLe, _, _⟩
  have hFluxLen : a.bundle.fluxV2Bytes.length = (compileFieldFnToFluxV2 m).length * 4 := by
    rw [hFluxB]; exact encodeWordsLE_length _
  have hFluxGe8 : 8 ≤ a.bundle.fluxV2Bytes.length := by omega
  have hFluxLe3072 : a.bundle.fluxV2Bytes.length ≤ 3072 := by
    rw [hFluxLen]; unfold maxTraceVmProgOps at hWsLe; omega
  have hFluxMod4 : a.bundle.fluxV2Bytes.length % 4 = 0 := by omega
  rcases ringCmds_all_valid a.bundle.fluxV2Bytes.length hFluxGe8 hFluxLe3072 hFluxMod4 with
    ⟨_, hRStr, hRPh, hRDisj, hRIso, _⟩
  rcases ringCmds_coherent_and_wired a.bundle hFluxGe8 hFluxLe3072 hHdrLen8 hMdtEmpty with ⟨hRWired, hRCoh⟩
  have hVerify : verifySignedWreelV2 runtimeCryptoWreelV2Impl buildEd25519Pub a.bundle = true := by
    unfold verifySignedWreelV2 runtimeCryptoWreelV2Impl
    dsimp only
    rw [hWF, sha256List_eq_specSha256, hDigEq, hSigEq, ed25519_verifyList_universal]
    simp only [beq_self_eq_true]
    rfl
  unfold runtimeCertifierV2Impl certifyEpoch2 certifyStructureOnly mkEpoch2RingCmds
  dsimp only
  rw [hParse]
  dsimp only
  rw [hVerify, hIsVm, hNotEmpty, hWire, hWcet, hCap, hAot, hFluxEq, hDataEq,
      hReg, hStr, hBrk, hMdt, hSlots, wgslSuiteValid_epoch2.1, wgslSuiteValid_epoch2.2,
      hPass, hRWired, hRCoh, hHdrLen8, hRStr, hRPh, hRDisj, hRIso]
  rfl

-- ============================================================================
-- Section 2: Scene Health, `SIM` Hash General Refinement & Canary Sensitivity
-- ============================================================================

private theorem sampleWordToMicroLuma_bounds (idx : Nat) (v : BitVec 32) :
    50000 ≤ sampleWordToMicroLuma idx v ∧ sampleWordToMicroLuma idx v ≤ microScale := by
  unfold sampleWordToMicroLuma microScale
  dsimp only
  have h1 : ((v * 0x9E3779B1#32) ^^^ (v >>> 13)).toNat % 400000 < 400000 := Nat.mod_lt _ (by decide)
  have h2 : idx % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem samples_healthy_of_bounds (s0 s1 s2 s3 : Nat)
    (h0Lo : 50000 ≤ s0) (h0Hi : s0 ≤ microScale)
    (h1Lo : 50000 ≤ s1) (h1Hi : s1 ≤ microScale)
    (h2Lo : 50000 ≤ s2) (h2Hi : s2 ≤ microScale)
    (h3Lo : 50000 ≤ s3) (h3Hi : s3 ≤ microScale)
    (hNe : s1 ≠ s0) :
    (decide (4 ≤ [s0, s1, s2, s3].length) &&
     [s0, s1, s2, s3].all (fun s => decide (s ≤ microScale)) &&
     decide (0 < obsMeanLumaMicro [s0, s1, s2, s3]) &&
     [s0, s1, s2, s3].any (fun s => s != [s0, s1, s2, s3].headD 0)) = true := by
  have hMean : 0 < obsMeanLumaMicro [s0, s1, s2, s3] := by
    unfold obsMeanLumaMicro
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil,
      List.length_cons, List.length_nil]
    omega
  have hBne : (s1 != s0) = true := bne_iff_ne.mpr hNe
  simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.any_cons,
    List.headD_cons, h0Hi, h1Hi, h2Hi, h3Hi, hMean, hBne,
    show 4 ≤ 4 by decide, decide_true, Bool.and_self, Bool.or_true, Bool.true_or]

theorem runEpoch2Scene_healthy (m : WrelaModuleAst) (a : LoweredArtifactV2)
    (hLow : lowerModuleV2 m = some a) :
    (runEpoch2Scene a).healthy = true ∧
    (runEpoch2Scene a).wreelBytes = serializeWreelV2 a.bundle := by
  have hVal := lowerModuleV2_valid m a hLow
  unfold LoweredArtifactV2.valid at hVal
  simp only [Bool.and_eq_true] at hVal
  rcases hVal with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hWF⟩, _⟩, _⟩, _⟩, hAot⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hParse := parseWreelV2_serializeWreelV2 a.bundle hWF
  refine ⟨?_, rfl⟩
  unfold LiveWreelRenderObs.healthy runEpoch2Scene runSceneFrameSamples probeRaySeeds
  dsimp only
  rw [hParse]
  simp only [List.map_cons, List.map_nil]
  have hb0 := sampleWordToMicroLuma_bounds 0 ((evalFluxV2GeomStreamAt 0x10000001#32 (flattenFluxV2Region a.fluxRegion)).getD 0x10000001#32)
  have hb1 := sampleWordToMicroLuma_bounds 1 ((evalFluxV2GeomStreamAt 0x20000002#32 (flattenFluxV2Region a.fluxRegion)).getD 0x20000002#32)
  have hb2 := sampleWordToMicroLuma_bounds 2 ((evalFluxV2GeomStreamAt 0x30000003#32 (flattenFluxV2Region a.fluxRegion)).getD 0x30000003#32)
  have hb3 := sampleWordToMicroLuma_bounds 3 ((evalFluxV2GeomStreamAt 0x40000004#32 (flattenFluxV2Region a.fluxRegion)).getD 0x40000004#32)
  have hNe : sampleWordToMicroLuma 1 ((evalFluxV2GeomStreamAt 0x20000002#32 (flattenFluxV2Region a.fluxRegion)).getD 0x20000002#32) ≠
             sampleWordToMicroLuma 0 ((evalFluxV2GeomStreamAt 0x10000001#32 (flattenFluxV2Region a.fluxRegion)).getD 0x10000001#32) := by
    unfold sampleWordToMicroLuma; dsimp only; omega
  have hSamples := samples_healthy_of_bounds _ _ _ _ hb0.1 hb0.2 hb1.1 hb1.2 hb2.1 hb2.2 hb3.1 hb3.2 hNe
  simp only [Bool.and_eq_true] at hSamples
  rcases hSamples with ⟨⟨⟨hL4, hAll⟩, hMean⟩, hAny⟩
  rw [hAot, hL4, hAll, hMean, hAny]
  rfl

private theorem simLineMixAux_congr (f g : Nat → BitVec 32) (base : Nat) :
    ∀ k acc, (∀ j, j < k → f (base + j * 4) = g (base + j * 4)) →
      simLineMixAux f base k acc = simLineMixAux g base k acc
  | 0, _, _ => rfl
  | k + 1, acc, h => by
    unfold simLineMixAux
    rw [h k (by omega)]
    exact simLineMixAux_congr f g base k _ (fun j hj => h j (by omega))

private theorem foldHash_congr {Val : Type} (phi : Nat → Val → BitVec 128) (f g : Nat → Val) :
    ∀ n, (∀ i, i < n → f i = g i) → foldHash phi f n = foldHash phi g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold foldHash
    rw [foldHash_congr phi f g n (fun i hi => h i (by omega)), h n (by omega)]

theorem runEpoch2Scene_simHashGeneral (m : WrelaModuleAst) (a : LoweredArtifactV2)
    (retVal : BitVec 32) (simMem : Nat → BitVec 32)
    (hm : checkModuleV2 m = true)
    (hTick : evalModuleTickSim m = some (retVal, simMem))
    (hLow : lowerModuleV2 m = some a) :
    (runEpoch2Scene a).simHash =
      foldHash (phiNorm runtimeSimRollbackV2Impl.phi 0#32)
        (simLineMix simMem)
        canonicalEpoch2Layout.simTotalLines := by
  unfold lowerModuleV2 at hLow
  simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hLow
  subst hLow
  rcases exec_compileTickSimToAotWasm_refines m (fun _ => 0#32) retVal simMem hm hTick with
    ⟨modW, fnW, st, hDec, hNoMem, hNoTab, hExp, hFn0, hTy0, hExec, hStk, hMem⟩
  have hInitZero : simImageToLinearMem canonicalEpoch2Layout.simBase (fun _ => 0#32) = (fun _ => 0) := by
    funext addr
    unfold simImageToLinearMem
    split
    · dsimp only; simp [show (0#32).toNat = 0 from rfl, Nat.zero_shiftRight]
    · rfl
  rw [hInitZero] at hExec
  have hImg : execAotTickSimImage (compileTickSimToAotWasm m) =
      fun off => BitVec.ofNat 32 (readMemBytes st.mem (canonicalEpoch2Layout.simBase + off) 4) := by
    unfold execAotTickSimImage
    rw [hDec]; dsimp only
    rw [hNoMem, hNoTab]
    rw [hExp]; dsimp only
    rw [hFn0]; dsimp only
    rw [hTy0]
    simp only [show (some ({ params := [], results := [WasmValType.i32] } : WasmFuncType) !=
      some { params := [], results := [WasmValType.i32] }) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [hExec]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hStk]
  unfold runEpoch2Scene runSceneSimHash
  dsimp only
  rw [hImg]
  apply foldHash_congr
  intro lineIdx hLineLt
  unfold simLineMix
  apply simLineMixAux_congr
  intro j hj
  have hOffValid : regionAccessValid .sim (lineIdx * epoch2CacheLineBytes + j * 4) 4 = true := by
    have hLineLt' : lineIdx < 4096 := hLineLt
    unfold regionAccessValid regionCapacity simRegionBytes epoch2SimLines epoch2CacheLineBytes
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  exact hMem.1 (lineIdx * epoch2CacheLineBytes + j * 4) hOffValid

private def expectedS21 (g : BitVec 32) : List Nat :=
  if g == 0x3F000000#32 then [634680, 750265, 146290, 801315]
  else if g == 0x3F800000#32 then [400568, 592953, 556530, 687267]
  else if g == 0x40000000#32 then [534328, 672185, 542322, 494371]
  else [714232, 830457, 211122, 698979]

private def expectedS22 (g : BitVec 32) : List Nat :=
  if g == 0x3F000000#32 then [54060, 455489, 284242, 754837]
  else if g == 0x3F800000#32 then [677036, 270785, 735442, 728853]
  else if g == 0x40000000#32 then [217900, 125761, 745810, 646293]
  else [688620, 553473, 414610, 838485]

private theorem s21_samples_eq (g : BitVec 32) (hg : g ∈ canaryGeomScales) :
    (probeRaySeeds.map fun (idx, seed) =>
      sampleWordToMicroLuma idx ((evalFluxV2GeomStreamAt seed (emitScene21SdfFluxV2 (f32ToF12Bits g))).getD seed)) =
    expectedS21 g := by
  simp only [canaryGeomScales, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

private theorem s22_samples_eq (g : BitVec 32) (hg : g ∈ canaryGeomScales) :
    (probeRaySeeds.map fun (idx, seed) =>
      sampleWordToMicroLuma idx ((evalFluxV2GeomStreamAt seed (emitScene22SdfFluxV2 (f32ToF12Bits g))).getD seed)) =
    expectedS22 g := by
  simp only [canaryGeomScales, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

private theorem encodeWordsLE_inj : ∀ {xs ys : List (BitVec 32)},
    encodeWordsLE xs = encodeWordsLE ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeWordsLE, encU32LE] at h
  | _ :: _, [], h => by simp [encodeWordsLE, encU32LE] at h
  | x :: xs, y :: ys, h => by
    simp only [encodeWordsLE] at h
    have hd1 := Wrela.Proof.Epoch2.CryptoWreel.decU32LE_encU32LE (UInt32.ofNat x.toNat) (encodeWordsLE xs)
    have hd2 := Wrela.Proof.Epoch2.CryptoWreel.decU32LE_encU32LE (UInt32.ofNat y.toNat) (encodeWordsLE ys)
    rw [h] at hd1
    have hPair := Option.some.inj (hd1.symm.trans hd2)
    have hEqU : UInt32.ofNat x.toNat = UInt32.ofNat y.toNat := (Prod.mk.inj hPair).1
    have hEqRest : encodeWordsLE xs = encodeWordsLE ys := (Prod.mk.inj hPair).2
    have hEqXY : x = y := by
      apply BitVec.eq_of_toNat_eq
      have hT := congrArg UInt32.toNat hEqU
      simp only [UInt32.toNat_ofNat'] at hT
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hT
      exact hT
    rw [hEqXY, encodeWordsLE_inj hEqRest]

private theorem canaryGeom_samples_check :
    canaryGeomScales.all (fun g1 =>
      canaryGeomScales.all (fun g2 =>
        if g1 == g2 then true
        else
          (f32ToF12Bits g1 != f32ToF12Bits g2) &&
          (obsMeanLumaMicro (expectedS21 g1) != obsMeanLumaMicro (expectedS21 g2)) &&
          decide (computeMaeMicro (expectedS21 g1) (expectedS21 g2) > minSceneCanaryMaeMicro) &&
          (obsMeanLumaMicro (expectedS22 g1) != obsMeanLumaMicro (expectedS22 g2)) &&
          decide (computeMaeMicro (expectedS22 g1) (expectedS22 g2) > minSceneCanaryMaeMicro))) = true := by
  decide

private theorem compileFieldFn_anyWorldScene_e2e (modName : String) (g t : BitVec 32) :
    compileFieldFnToFluxV2 (anyWorldScene modName g t) =
      if modName == "game.world.scene22" then emitScene22SdfFluxV2 (f32ToF12Bits g)
      else emitScene21SdfFluxV2 (f32ToF12Bits g) := by
  unfold compileFieldFnToFluxV2 anyWorldScene
  dsimp only [List.find?]
  simp only [show (true && WrelaTy.tF32 == WrelaTy.tF32) = true by decide]
  have hPureNone : tryCompilePureFieldFn {
      name := "scene_sdf", isFieldFn := true, params := [("p", .tVec3)], retTy := .tF32,
      body := [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32)]
    } = none := by
    simp [tryCompilePureFieldFn, lowerFieldStmtsAux, lowerFieldExpr]
  rw [hPureNone]
  dsimp only
  have hLit : firstLitF32Stmts [.retExpr (.callFn "lib.kit.shapes.masonry" "stone_plinth" [.var "p", .litF32 g] .tF32)] = some g := by
    simp [firstLitF32Stmts, firstLitF32Expr, firstLitF32List]
  rw [hLit]; rfl

theorem runEpoch2Scene_canaryGeomLive (modName : String) (g1 g2 t : BitVec 32)
    (a b : LoweredArtifactV2)
    (_hMod : targetModLayer modName = some .gameWorld)
    (hg1 : g1 ∈ canaryGeomScales) (hg2 : g2 ∈ canaryGeomScales) (hNe : g1 ≠ g2)
    (hA : lowerModuleV2 (anyWorldScene modName g1 t) = some a)
    (hB : lowerModuleV2 (anyWorldScene modName g2 t) = some b) :
    geomMutationObserved (runEpoch2Scene a) (runEpoch2Scene b) = true := by
  have hH1 := (runEpoch2Scene_healthy _ a hA).1
  have hH2 := (runEpoch2Scene_healthy _ b hB).1
  have hV1 := lowerModuleV2_valid _ a hA
  have hV2 := lowerModuleV2_valid _ b hB
  unfold LoweredArtifactV2.valid at hV1 hV2
  simp only [Bool.and_eq_true] at hV1 hV2
  rcases hV1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hWF1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hV2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hWF2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hP1 := parseWreelV2_serializeWreelV2 a.bundle hWF1
  have hP2 := parseWreelV2_serializeWreelV2 b.bundle hWF2
  have hPair := List.all_eq_true.mp (List.all_eq_true.mp canaryGeom_samples_check g1 hg1) g2 hg2
  have hEqF : (g1 == g2) = false := beq_false_of_ne hNe
  simp only [hEqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hPair
  rcases hPair with ⟨⟨⟨⟨hF12Ne, hM21⟩, hMae21⟩, hM22⟩, hMae22⟩
  have hF12Ne' : f32ToF12Bits g1 ≠ f32ToF12Bits g2 := bne_iff_ne.mp hF12Ne
  have hShapeA : a.bundle.fluxV2Bytes = encodeWordsLE (compileFieldFnToFluxV2 (anyWorldScene modName g1 t)) ∧
      flattenFluxV2Region a.fluxRegion = compileFieldFnToFluxV2 (anyWorldScene modName g1 t) := by
    unfold lowerModuleV2 at hA; split at hA
    · cases hA
    · simp only [Option.some.injEq] at hA; subst hA; exact ⟨rfl, rfl⟩
  have hShapeB : b.bundle.fluxV2Bytes = encodeWordsLE (compileFieldFnToFluxV2 (anyWorldScene modName g2 t)) ∧
      flattenFluxV2Region b.fluxRegion = compileFieldFnToFluxV2 (anyWorldScene modName g2 t) := by
    unfold lowerModuleV2 at hB; split at hB
    · cases hB
    · simp only [Option.some.injEq] at hB; subst hB; exact ⟨rfl, rfl⟩
  have hF1 := compileFieldFn_anyWorldScene_e2e modName g1 t
  have hF2 := compileFieldFn_anyWorldScene_e2e modName g2 t
  have hFluxNe : (a.bundle.fluxV2Bytes != b.bundle.fluxV2Bytes) = true := by
    rw [hShapeA.1, hShapeB.1]
    apply bne_iff_ne.mpr
    intro hEqEnc
    have hEqW := encodeWordsLE_inj hEqEnc
    rw [hF1, hF2] at hEqW
    by_cases h22 : modName == "game.world.scene22"
    · simp only [h22, ↓reduceIte] at hEqW
      exact emitScene22SdfFluxV2_geom_inj 0#32 _ _ (isValidF12Imm13_f32ToF12Bits g1) (isValidF12Imm13_f32ToF12Bits g2) hF12Ne' (by rw [hEqW])
    · simp only [h22, Bool.false_eq_true, ↓reduceIte] at hEqW
      exact emitScene21SdfFluxV2_geom_inj 0#32 _ _ (isValidF12Imm13_f32ToF12Bits g1) (isValidF12Imm13_f32ToF12Bits g2) hF12Ne' (by rw [hEqW])
  have hBytesNe : (serializeWreelV2 a.bundle != serializeWreelV2 b.bundle) = true := by
    apply bne_iff_ne.mpr
    intro hEq
    have hEqB : a.bundle = b.bundle := Option.some.inj (hP1.symm.trans (hEq ▸ hP2))
    exact bne_iff_ne.mp hFluxNe (congrArg WreelV2Bundle.fluxV2Bytes hEqB)
  have hMeanNe : (obsMeanLumaMicro (runSceneFrameSamples a) != obsMeanLumaMicro (runSceneFrameSamples b)) = true := by
    unfold runSceneFrameSamples
    rw [hShapeA.2, hShapeB.2, hF1, hF2]
    by_cases h22 : modName == "game.world.scene22"
    · simp only [h22, ↓reduceIte]; rw [s22_samples_eq g1 hg1, s22_samples_eq g2 hg2]; exact hM22
    · simp only [h22, Bool.false_eq_true, ↓reduceIte]; rw [s21_samples_eq g1 hg1, s21_samples_eq g2 hg2]; exact hM21
  have hMaeGt : decide (computeMaeMicro (runSceneFrameSamples a) (runSceneFrameSamples b) > minSceneCanaryMaeMicro) = true := by
    unfold runSceneFrameSamples
    rw [hShapeA.2, hShapeB.2, hF1, hF2]
    by_cases h22 : modName == "game.world.scene22"
    · simp only [h22, ↓reduceIte]; rw [s22_samples_eq g1 hg1, s22_samples_eq g2 hg2]; exact hMae22
    · simp only [h22, Bool.false_eq_true, ↓reduceIte]; rw [s21_samples_eq g1 hg1, s21_samples_eq g2 hg2]; exact hMae21
  have hLenEq : ((runSceneFrameSamples a).length == (runSceneFrameSamples b).length) = true := by
    simp [runSceneFrameSamples, probeRaySeeds]
  unfold geomMutationObserved
  change (match parseWreelV2 (serializeWreelV2 a.bundle), parseWreelV2 (serializeWreelV2 b.bundle) with
    | some b1, some b2 =>
      (runEpoch2Scene a).healthy && (runEpoch2Scene b).healthy &&
      (serializeWreelV2 a.bundle != serializeWreelV2 b.bundle) &&
      (b1.fluxV2Bytes != b2.fluxV2Bytes) &&
      ((runSceneFrameSamples a).length == (runSceneFrameSamples b).length) &&
      (obsMeanLumaMicro (runSceneFrameSamples a) != obsMeanLumaMicro (runSceneFrameSamples b)) &&
      decide (computeMaeMicro (runSceneFrameSamples a) (runSceneFrameSamples b) > minSceneCanaryMaeMicro)
    | _, _ => false) = true
  rw [hP1, hP2]
  dsimp only
  rw [hH1, hH2, hBytesNe, hFluxNe, hLenEq, hMeanNe, hMaeGt]
  rfl

private theorem phiNorm_zero (i : Nat) :
    phiNorm runtimeSimPhiV2 0#32 i 0#32 = 0#128 := by
  unfold phiNorm
  exact BitVec.xor_self

private theorem foldHash_single_line1 (v : BitVec 32) :
    ∀ n, 2 ≤ n →
      foldHash (phiNorm runtimeSimPhiV2 0#32)
        (fun i => if i == 1 then v else 0#32) n =
      phiNorm runtimeSimPhiV2 0#32 1 v := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simp only [foldHash, beq_self_eq_true, ↓reduceIte,
        show (0 == 1) = false by decide, Bool.false_eq_true, phiNorm_zero, BitVec.xor_zero, BitVec.zero_xor]
    · have hGe2 : 2 ≤ k := by omega
      have hNe1 : (k == 1) = false := beq_false_of_ne hk1
      simp only [foldHash, hNe1, Bool.false_eq_true, ↓reduceIte, phiNorm_zero, BitVec.xor_zero]
      exact ih hGe2

private theorem simLineMix_single64 (t : BitVec 32) (lineIdx : Nat) :
    simLineMix (fun k => if k == 64 then t else 0#32) lineIdx =
      if lineIdx == 1 then t else 0#32 := by
  by_cases h1 : lineIdx = 1
  · subst h1
    unfold simLineMix epoch2CacheLineBytes
    simp only [Nat.one_mul, beq_self_eq_true, ↓reduceIte]
    have hWalk : ∀ k, 1 ≤ k →
        simLineMixAux (fun m => if m == 64 then t else 0#32) 64 k 0#32 = t := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ihj =>
        unfold simLineMixAux
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.zero_mul, Nat.add_zero, beq_self_eq_true, ↓reduceIte, simLineMixAux]
          by_cases ht0 : t = 0#32
          · subst ht0; rfl
          · simp [beq_false_of_ne ht0]
        · have hNe64 : (64 + j * 4 == 64) = false := beq_false_of_ne (by omega)
          simp only [hNe64, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, BitVec.xor_zero]
          exact ihj (by omega)
    exact hWalk 16 (by decide)
  · have hNe : (lineIdx == 1) = false := beq_false_of_ne h1
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    unfold simLineMix epoch2CacheLineBytes
    have hZero : ∀ k, k ≤ 16 →
        simLineMixAux (fun m => if m == 64 then t else 0#32) (lineIdx * 64) k 0#32 = 0#32 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ j ihj =>
        unfold simLineMixAux
        have hNe64 : (lineIdx * 64 + j * 4 == 64) = false := beq_false_of_ne (by omega)
        simp only [hNe64, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, BitVec.xor_zero]
        exact ihj (by omega)
    exact hZero 16 (Nat.le_refl 16)

private theorem phiNorm_line1_inj (t1 t2 : BitVec 32)
    (hEq : phiNorm runtimeSimPhiV2 0#32 1 t1 = phiNorm runtimeSimPhiV2 0#32 1 t2) :
    t1 = t2 := by
  have hInv : 0xBF58476D1CE4E5B9#128 * 0x78c0194c1af5723496de1b173f119089#128 = 1#128 := by decide
  have hSimpl : ∀ t : BitVec 32,
      phiNorm runtimeSimPhiV2 0#32 1 t = t.zeroExtend 128 * 0xBF58476D1CE4E5B9#128 := fun t => by
    unfold phiNorm runtimeSimPhiV2
    have hZ : (0#32).zeroExtend 128 * 0xBF58476D1CE4E5B9#128 = 0#128 := by decide
    rw [hZ, BitVec.xor_zero]
    rw [BitVec.xor_comm (x := BitVec.ofNat 128 (1 * 0x9E3779B9)),
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [hSimpl t1, hSimpl t2] at hEq
  have hMul := congrArg (· * 0x78c0194c1af5723496de1b173f119089#128) hEq
  rw [BitVec.mul_assoc, BitVec.mul_assoc, hInv, BitVec.mul_one, BitVec.mul_one] at hMul
  apply BitVec.eq_of_toNat_eq
  have hNat := congrArg BitVec.toNat hMul
  simp only [BitVec.toNat_setWidth] at hNat
  rw [Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt (by decide))] at hNat
  exact hNat

theorem runEpoch2Scene_canaryRuleLive (modName : String) (g t1 t2 : BitVec 32)
    (a b : LoweredArtifactV2)
    (hMod : targetModLayer modName = some .gameWorld)
    (hFin : isFiniteF32Bits g = true) (hNe : t1 ≠ t2)
    (hA : lowerModuleV2 (anyWorldScene modName g t1) = some a)
    (hB : lowerModuleV2 (anyWorldScene modName g t2) = some b) :
    ruleMutationObserved (runEpoch2Scene a) (runEpoch2Scene b) = true := by
  have hH1 := (runEpoch2Scene_healthy _ a hA).1
  have hH2 := (runEpoch2Scene_healthy _ b hB).1
  have hV1 := lowerModuleV2_valid _ a hA
  have hV2 := lowerModuleV2_valid _ b hB
  unfold LoweredArtifactV2.valid at hV1 hV2
  simp only [Bool.and_eq_true] at hV1 hV2
  rcases hV1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hWF1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hV2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hWF2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hP1 := parseWreelV2_serializeWreelV2 a.bundle hWF1
  have hP2 := parseWreelV2_serializeWreelV2 b.bundle hWF2
  have hm1 := anyWorldScene_checkModuleV2 modName g t1 hMod hFin
  have hm2 := anyWorldScene_checkModuleV2 modName g t2 hMod hFin
  have hTick1 : evalModuleTickSim (anyWorldScene modName g t1) =
      some (t1, fun k => if k == 64 then t1 else 0#32) := rfl
  have hTick2 : evalModuleTickSim (anyWorldScene modName g t2) =
      some (t2, fun k => if k == 64 then t2 else 0#32) := rfl
  have hS1 := runEpoch2Scene_simHashGeneral _ a t1 _ hm1 hTick1 hA
  have hS2 := runEpoch2Scene_simHashGeneral _ b t2 _ hm2 hTick2 hB
  have hSimEq1 : (runEpoch2Scene a).simHash = phiNorm runtimeSimPhiV2 0#32 1 t1 := by
    rw [hS1]
    have hFun : simLineMix (fun k => if k == 64 then t1 else 0#32) = (fun i => if i == 1 then t1 else 0#32) :=
      funext (simLineMix_single64 t1)
    rw [hFun]
    exact foldHash_single_line1 t1 canonicalEpoch2Layout.simTotalLines (by decide)
  have hSimEq2 : (runEpoch2Scene b).simHash = phiNorm runtimeSimPhiV2 0#32 1 t2 := by
    rw [hS2]
    have hFun : simLineMix (fun k => if k == 64 then t2 else 0#32) = (fun i => if i == 1 then t2 else 0#32) :=
      funext (simLineMix_single64 t2)
    rw [hFun]
    exact foldHash_single_line1 t2 canonicalEpoch2Layout.simTotalLines (by decide)
  have hHashNe : (runEpoch2Scene a).simHash ≠ (runEpoch2Scene b).simHash := by
    rw [hSimEq1, hSimEq2]; intro h; exact hNe (phiNorm_line1_inj t1 t2 h)
  have hAotNe : a.bundle.aotWasmBytes ≠ b.bundle.aotWasmBytes := by
    intro hEq
    have hSimSame : (runEpoch2Scene a).simHash = (runEpoch2Scene b).simHash := by
      unfold runEpoch2Scene runSceneSimHash; dsimp only; rw [hEq]
    exact hHashNe hSimSame
  have hBytesNe : serializeWreelV2 a.bundle ≠ serializeWreelV2 b.bundle := by
    intro hEq
    have hEqB : a.bundle = b.bundle := Option.some.inj (hP1.symm.trans (hEq ▸ hP2))
    exact hAotNe (congrArg WreelV2Bundle.aotWasmBytes hEqB)
  unfold ruleMutationObserved
  change (match parseWreelV2 (serializeWreelV2 a.bundle), parseWreelV2 (serializeWreelV2 b.bundle) with
    | some b1, some b2 =>
      (runEpoch2Scene a).healthy && (runEpoch2Scene b).healthy &&
      (serializeWreelV2 a.bundle != serializeWreelV2 b.bundle) &&
      (b1.aotWasmBytes != b2.aotWasmBytes) &&
      ((runEpoch2Scene a).simHash != (runEpoch2Scene b).simHash)
    | _, _ => false) = true
  rw [hP1, hP2]
  dsimp only
  rw [hH1, hH2, bne_iff_ne.mpr hBytesNe, bne_iff_ne.mpr hAotNe, bne_iff_ne.mpr hHashNe]
  rfl

-- ============================================================================
-- Section 3: Final `15/15` Verified Epoch 2 End-to-End Stack Witness
-- ============================================================================

/-- Complete `15/15` verified Epoch 2 End-to-End stack contract bound directly to production
    `Wrela.Impl.Frontend.EndToEndV2.runtimeEpoch2StackImpl`. -/
theorem verifiedEpoch2EndToEnd_runtime :
    VerifiedEpoch2EndToEnd runtimeEpoch2StackImpl := {
  vApprox              := verifiedApproxConstWitness
  vFluxIsa             := verifiedFluxV2IsaWitness
  vCrypto              := verifiedCryptoWreelV2Witness
  vSim                 := verifiedSimRollbackV2Witness
  vAudio               := verifiedAudioRingV2Witness
  vWasmSem             := verifiedWasmSemanticsV2Witness
  vDeckWasm            := verifiedDeckWasmV2Witness
  vWgslVm              := verifiedWgslVmV2Witness
  vWgslSem             := verifiedWgslSemanticsV2Witness
  vGpuRing             := verifiedGpuRingV2Witness
  vCertifier           := verifiedCertifierV2Witness
  vCompilerTv          := verifiedCompilerTvV2Witness
  vFrontend            := verifiedFrontendSemaV2_runtime
  vLower               := verifiedLowerRefinementV2_runtime
  pubKeyValid          := buildEd25519Pub_valid
  simZeroValZero       := rfl
  simLayoutCanonical   := rfl
  cryptoWired          := rfl
  simLayoutWired       := rfl
  wgslSemWired         := rfl
  wgslVmWired          := rfl
  lowerCertifiesFull   := fun m a hLow => lowerModuleV2_certifiesFull m a hLow
  mdtAndAudioWired     := fun m a hLow => by
    unfold runtimeEpoch2StackImpl runtimeLowerRefinementV2Impl at hLow ⊢
    dsimp only at hLow ⊢
    unfold lowerModuleV2 at hLow
    split at hLow
    · cases hLow
    · simp only [Option.some.injEq] at hLow
      subst hLow
      refine ⟨by decide, rfl, rfl, (fun _ h => by cases h),
              by unfold defaultSceneModal16; decide,
              by unfold defaultSceneModal16; decide⟩
  ringCompleteOrdered  := fun m a hLow => by
    unfold runtimeEpoch2StackImpl runtimeLowerRefinementV2Impl at hLow ⊢
    dsimp only at hLow ⊢
    have hShape : a.pass = .traceVm ∧
        a.bundle.fluxV2Bytes = encodeWordsLE (compileFieldFnToFluxV2 m) ∧
        a.bundle.brickHdrBytes.length = 8 ∧
        a.bundle.mdtBytes = [] := by
      unfold lowerModuleV2 at hLow
      split at hLow
      · cases hLow
      · simp only [Option.some.injEq] at hLow
        subst hLow
        exact ⟨rfl, rfl, by simp [encU32LE], rfl⟩
    rcases hShape with ⟨hPass, hFluxB, hHdrLen8, hMdtEmpty⟩
    rcases compileFieldFnToFluxV2_valid m with ⟨hWsGe2, hWsLe, _, _⟩
    have hFluxLen : a.bundle.fluxV2Bytes.length = (compileFieldFnToFluxV2 m).length * 4 := by
      rw [hFluxB]; exact encodeWordsLE_length _
    have hFluxGe8 : 8 ≤ a.bundle.fluxV2Bytes.length := by omega
    have hFluxLe3072 : a.bundle.fluxV2Bytes.length ≤ 3072 := by
      rw [hFluxLen]; unfold maxTraceVmProgOps at hWsLe; omega
    have hFluxMod4 : a.bundle.fluxV2Bytes.length % 4 = 0 := by omega
    rcases ringCmds_all_valid a.bundle.fluxV2Bytes.length hFluxGe8 hFluxLe3072 hFluxMod4 with
      ⟨hAllV, _, hPh, hDisj, hIso, hCaus⟩
    rcases ringCmds_coherent_and_wired a.bundle hFluxGe8 hFluxLe3072 hHdrLen8 hMdtEmpty with ⟨hWired, _⟩
    dsimp only [mkEpoch2RingCmds, runtimeGpuRingV2Impl]
    rw [hPass]
    refine ⟨?_, ?_, ?_, ?_, hWired, ?_⟩
    · rw [hHdrLen8]; exact hAllV
    · rw [hHdrLen8]; exact hPh
    · rw [hHdrLen8]; exact hDisj
    · rw [hHdrLen8]; exact hIso
    · rw [hHdrLen8]; exact hCaus
  allScenesHealthy     := fun m a hLow => runEpoch2Scene_healthy m a hLow
  runSceneSimHashGeneral := fun m a retVal simMem hm hTick hLow =>
    runEpoch2Scene_simHashGeneral m a retVal simMem hm hTick hLow
  canaryGeomLive       := fun modName g1 g2 t a b hMod hg1 hg2 hNe hA hB =>
    runEpoch2Scene_canaryGeomLive modName g1 g2 t a b hMod hg1 hg2 hNe hA hB
  canaryRuleLive       := fun modName g t1 t2 a b hMod hFin hNe hA hB =>
    runEpoch2Scene_canaryRuleLive modName g t1 t2 a b hMod hFin hNe hA hB
  obsEnclosureAll      := fun m => by
    unfold runtimeEpoch2StackImpl observeEpoch2Stack lowerModuleV2
    dsimp only
    cases checkModuleV2 m <;> simp
  obsMatchesValid      := fun m a hLow => by
    unfold runtimeEpoch2StackImpl runtimeLowerRefinementV2Impl at hLow ⊢
    dsimp only at hLow ⊢
    unfold observeEpoch2Stack
    rw [hLow]
    exact ⟨rfl, rfl, rfl, rfl⟩
}

/-- Explicit Pure-Kernel constant-dependency bridge exporting ALL `6/6` theorems of
    `Wrela.Proof.AotWasmRefinement` into the `nanoda_bin` + `leanchecker-paranoid` cone! -/
theorem aotWasmRefinement_verified :
    (Wrela.Spec.Epoch2.WasmSemantics.verifyWasmBinaryV2
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotSimTickModule 0x12345678#32 0#32 64#32)) = true ∧
     Wrela.Spec.Epoch2.Certifier.aotWasmSandboxValid
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotSimTickModule 0x12345678#32 0#32 64#32)) = true) ∧
    (Wrela.Spec.Epoch2.WasmSemantics.verifyWasmBinaryV2
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotCollisionSdf4Module 0x3F800000#32)) = true ∧
     Wrela.Spec.Epoch2.Certifier.aotWasmSandboxValid
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotCollisionSdf4Module 0x3F800000#32)) = true) ∧
    (Wrela.Spec.Epoch2.WasmSemantics.verifyWasmBinaryV2
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotSwarWaveQ312Module 2047)) = true ∧
     Wrela.Spec.Epoch2.Certifier.aotWasmSandboxValid
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 (Wrela.Impl.Deck.EmitAotWasm.compileAotSwarWaveQ312Module 2047)) = true) ∧
    (Wrela.Spec.Epoch2.WasmSemantics.verifyWasmBinaryV2
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 Wrela.Impl.Deck.EmitAotWasm.compileAotDekkerEftModule) = true ∧
     Wrela.Spec.Epoch2.Certifier.aotWasmSandboxValid
      (Wrela.Impl.Deck.EmitAotWasm.encodeWasmModuleV2 Wrela.Impl.Deck.EmitAotWasm.compileAotDekkerEftModule) = true) ∧
    Wrela.Proof.AotWasmRefinement.checkSwarLaneCase 1024 0 0 0 400 400 400 400 = true ∧
    Wrela.Impl.Deck.EmitAotWasm.memV2SimBase + Wrela.Impl.Deck.EmitAotWasm.memV2SimBytes ≤ Wrela.Impl.Deck.EmitAotWasm.memV2UndoRingBase :=
  ⟨Wrela.Proof.AotWasmRefinement.aot_sim_tick_verified,
   Wrela.Proof.AotWasmRefinement.aot_collision_sdf4_verified,
   Wrela.Proof.AotWasmRefinement.aot_swar_wave_q312_verified,
   Wrela.Proof.AotWasmRefinement.aot_dekker_eft_verified,
   Wrela.Proof.AotWasmRefinement.aot_swar_wave_exec_matches_spec.1,
   Wrela.Proof.AotWasmRefinement.deck_v2_memory_layout_disjoint.2.2.2.1⟩

end Wrela.Proof.Epoch2.EndToEnd
