/-
Epoch 3 Track C5 Production Confirmed-Horizon Rollback Netcode & `WTZ3` Spell Policy Engine
(`Wrela.Impl.Opt.Netcode`).

Zero `Lean.*` imports, zero `Mathlib.*`, zero `@[extern]`, zero `partial`, zero wildcards on closed enums.
- Exports `runtimeNetcodeImpl : NetcodeImpl` bound and proved directly in `Wrela/Proof/Epoch3/Netcode.lean`!
- Runs deterministic `N`-peer confirmed-horizon rollback over Epoch 2's locked `256 KiB` `snap`
  checkpoint (`0x140000`) and circular `<= 64`-tick input ring inside `SCRATCH` `[0x250000, 0x260000)`.
- Certifies cast-time Pure-`.wrela` `WTZ3` spells via `checkWtz3SpellPolicy` + `evalWtz3TapeSpec`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch3.Netcode

namespace Wrela.Impl.Opt.Netcode

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch3.Netcode

/-- Production `GenesisObs` observer for live rollback peer state. -/
def observeRollbackRuntime (st : RollbackPeerState) : GenesisObs := {
  memImage          := []
  outputWords       := st.headMem
  simHash           := computeSimImageHash st.headMem
  stepsUsed         := st.headTick
  gpuBarrierUniform := true
  vramDisjoint      := st.wf
  enclosureValid    := st.wf
}

/-- Production Epoch 3 Track C5 `NetcodeImpl` proved directly in `Wrela/Proof/Epoch3/Netcode.lean`. -/
def runtimeNetcodeImpl : NetcodeImpl := {
  prodMemConfig        := canonicalNetcodeMemCfg
  prodTickWasm         := canonicalTickSimWasm
  validateMemoryConfig := NetcodeMemoryConfig.valid
  validateTickWasm     := isTierATickSimModule
  deliver              := deliverPacket
  stepHead             := stepPeerHead
  checkConvergence     := checkTwoPeerConvergence
  certifySpell         := checkWtz3SpellPolicy
  certifyAutoTune      := checkAutoTuneCandidate
  observeRollback      := observeRollbackRuntime
}

end Wrela.Impl.Opt.Netcode
