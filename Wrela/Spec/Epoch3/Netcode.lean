/-
Epoch 3 Track C5 Verified MMO Rollback Netcode, Proof-Carrying `WTZ3` Spells, &
Certified Auto-Tuner Specification (`Wrela.Spec.Epoch3.Netcode`).

Pure-Kernel Tier (`Init` / `Std` + locked `Wrela.Spec.*` only; zero `Mathlib.*`, zero `Lean.*`,
zero `partial`, zero wildcards on closed enums).

Defines:
1. Confirmed-horizon `N`-peer rollback netcode anchored to Epoch 2's locked `256 KiB` `snap`
   checkpoint (`canonicalEpoch2Layout.snapBase = 0x140000`) and circular `<= 64`-tick × `N`-peer
   input log (`<= 16 KiB` strictly inside `SCRATCH` `[0x250000, 0x260000)`, disjoint from
   `DECK_STATE`, `LRU_GEN_TABLE`, `GATE_BITMAP`, `SIM`, `undo_ring`, `snap`, `WTZ3` scratch,
   `deck_check_aot_wasm` scratch, `PERSIST`, `GPU_RING`, and `UI_COMMIT`), keeping `SimRollback`'s
   `undo_ring` strictly for intra-tick speculation (`D_max = 16`, canonical peer ordering
   `0 .. N - 1`, non-equivocating authenticated `(peerId, tick)` inputs, duplicate-packet
   idempotence, future-tick circular-ring bounds, full-module Tier A `tick_sim` WASM gate, and
   online schedule-order rollback convergence).
2. Live Pure-`.wrela` proof-carrying `WTZ3` spell certification policy bound directly to
   `GameInvariants.cykCountParses` (`== 1`), bounded `energy_q16` conservation,
   `GameInvariants.everyStrikeCounterable` (`1 ≤ maxHops ≤ 8`), `DeckWasm.validWtz3SpellTape`
   (`1..260` ops), `0` client signing keys, `0` runtime compiles, and strict `< 500 us` cast time.
3. Certified multi-GPU closed-loop auto-tuner contract structurally linking `afterNode` to
   `FluxDomainExpr` via `rvsdgToFluxDomainExpr?` (preventing `FieldCert` bypass), rejecting
   no-op `.refl` / `before == after` rewrites, pinning all `9/9` real `tools/machines/*.json`
   GPU profiles, enforcing `0 < simTimeMs < 10`, `<= 30` Ring 2 MDT slots, `<= 5%` max regression
   across all `9/9` GPUs, and strict Pareto dominance on `(m4_air, amd_rdna2_handheld)`.
4. Positive controls and all `3` isolated Section 6.2 negative witnesses (`#20..#22`).
-/

import Wrela.Spec.Genesis
import Wrela.Spec.GameInvariants
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.SimRollback
import Wrela.Spec.Epoch2.WasmSemantics
import Wrela.Spec.Epoch2.DeckWasm
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Spec.Epoch3.VisualCert

namespace Wrela.Spec.Epoch3.Netcode

open Wrela.Spec.Genesis
open Wrela.Spec.GameInvariants
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.SimRollback
open Wrela.Spec.Epoch2.WasmSemantics
open Wrela.Spec.Epoch2.DeckWasm
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Spec.Epoch3.VisualCert

-- ============================================================================
-- Section 1: Confirmed-Horizon Rollback Memory Layout & Full-Module Tier A Gate
-- ============================================================================

def netcodeMaxSpecDepth : Nat := 16          -- `D_max = 16` speculative ticks ahead of `T_conf`
def netcodeMaxInputRingTicks : Nat := 64     -- circular `<= 64`-tick input log
def netcodeMaxPeers : Nat := 16              -- `1 <= N <= 16` peers per shard
def netcodeInputEntryBytes : Nat := 16       -- 16 B per `(peerId, tick, actionWord, authTag)`
def netcodeMaxInputRingBytes : Nat := 16384  -- `<= 16 KiB` strictly inside `SCRATCH`
/-- Epoch 2 `deck.wasm` `SCRATCH` sub-band reserved for netcode input log (`[0x250000, 0x260000)`):
    strictly above `DECK_STATE`/`SIM`/`UNDO_RING`/`SIM_SNAPSHOT_0..3` (`0x140000..0x23FFFF`),
    `WTZ3` tape+regfile (`0x240000..0x24401F`), and `deck_check_aot_wasm` scratch (`0x245000..0x245007`),
    and strictly below `PERSIST` (`0x260000`) / `GPU_RING` (`0x280000`) / `UI_COMMIT` (`0x2A0000`)! -/
def netcodeScratchRegionLo : Nat := 0x250000
def netcodeScratchRegionHi : Nat := 0x260000

/-- Rollback memory configuration anchored to Epoch 2's locked `canonicalEpoch2Layout`. -/
structure NetcodeMemoryConfig where
  layout            : RegionLayout
  inputRingBase     : Nat
  inputRingBytes    : Nat
  inputRingTicks    : Nat
  peerCount         : Nat
  maxSpecDepth      : Nat
  undoRingIntraTick : Bool
  deriving DecidableEq, BEq

/-- Validates that:
    1. `snap_confirmed` uses Epoch 2's locked `256 KiB` `snap` region (`canonicalEpoch2Layout`),
    2. Circular input log (`<= 16 KiB`) fits strictly inside `SCRATCH` `[0x250000, 0x260000)`
       with 16-byte alignment (disjoint from `DECK_STATE`, `SIM`, `undo_ring`, `snap`, `WTZ3`,
       `deck_check_aot_wasm`, `PERSIST`, `GPU_RING`, `UI_COMMIT`),
    3. `D_max = 16`, `2 * D_max ≤ inputRingTicks ≤ 64`, `1 ≤ peerCount ≤ 16`,
    4. `undo_ring` is strictly intra-tick only (`undoRingIntraTick = true`)! -/
def NetcodeMemoryConfig.valid (cfg : NetcodeMemoryConfig) : Bool :=
  cfg.layout == canonicalEpoch2Layout &&
  cfg.layout.valid &&
  decide (cfg.peerCount ≥ 1) &&
  decide (cfg.peerCount ≤ netcodeMaxPeers) &&
  decide (cfg.maxSpecDepth = netcodeMaxSpecDepth) &&
  decide (cfg.inputRingTicks ≥ 2 * cfg.maxSpecDepth) &&
  decide (cfg.inputRingTicks ≤ netcodeMaxInputRingTicks) &&
  decide (cfg.inputRingBytes ≥ cfg.inputRingTicks * cfg.peerCount * netcodeInputEntryBytes) &&
  decide (cfg.inputRingBytes ≤ netcodeMaxInputRingBytes) &&
  decide (cfg.inputRingBase % 16 = 0) &&
  decide (netcodeScratchRegionLo ≤ cfg.inputRingBase) &&
  decide (cfg.inputRingBase + cfg.inputRingBytes ≤ netcodeScratchRegionHi) &&
  decide (cfg.layout.snapBase + 4 * cfg.layout.simBytes ≤ netcodeScratchRegionLo) &&
  cfg.undoRingIntraTick

def isTierAWasmValType : WasmValType → Bool
  | .i32 | .i64 => true
  | .f32 | .f64 | .v128 => false

def isTierAWasmBlockType : WasmBlockType → Bool
  | .empty => true
  | .val vt => isTierAWasmValType vt

-- Checks that a `WasmInst` belongs strictly to Tier A deterministic integer/bitwise/
-- structured-control ops (rejecting all float NaN-payload ops, trapping integer div/rem,
-- unverified SIMD, non-Tier-A block types, and out-of-bounds calls!).
mutual
def isTierATickWasmInst (nFuncs : Nat) : WasmInst → Bool
  | .nop | .drop | .select | .br _ | .brIf _ | .ret
  | .localGet _ | .localSet _ | .localTee _
  | .i32Load _ _ | .i64Load _ _ | .i32Store _ _ | .i64Store _ _
  | .i32Const _ | .i64Const _
  | .i32Eqz | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32LeU | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i64Eqz | .i64Eq | .i64LtS
  | .i64Add | .i64Sub | .i64Mul | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU
  | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U => true
  | .call fnIdx => decide (fnIdx < nFuncs)
  | .block bt body => isTierAWasmBlockType bt && isTierATickWasmList nFuncs body
  | .loop bt body => isTierAWasmBlockType bt && isTierATickWasmList nFuncs body
  | .ifElse bt tBody eBody =>
    isTierAWasmBlockType bt && isTierATickWasmList nFuncs tBody && isTierATickWasmList nFuncs eBody
  | .f32Load _ _ | .f64Load _ _ | .f32Store _ _ | .f64Store _ _
  | .f32Const _ | .f64Const _
  | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .f32Eq | .f32Lt | .f32Gt | .f32Abs | .f32Neg | .f32Sqrt
  | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .i32ReinterpretF32 | .f32ReinterpretI32
  | .f64Eq | .f64Lt | .f64Gt | .f64Abs | .f64Neg | .f64Sqrt
  | .f64Add | .f64Sub | .f64Mul | .f64Div
  | .i64ReinterpretF64 | .f64ReinterpretI64
  | .simd _ => false

def isTierATickWasmList (nFuncs : Nat) : List WasmInst → Bool
  | [] => true
  | x :: xs => isTierATickWasmInst nFuncs x && isTierATickWasmList nFuncs xs
end

/-- Full-module Tier A gate for authoritative `tick_sim` AOT WASM:
    1. Passes Epoch 2 `checkStaticModuleV2 m` (64-page fixed memory — local OR imported `deck.memory` —
       zero `memory.grow`, zero function imports so every `.call fnIdx` targets `m.funcs[fnIdx]?`),
    2. `!m.funcs.isEmpty` and at least one exported function (`m.exports.any (e.kind == .func)`),
    3. Every `WasmFuncType` in `m.types` uses strictly `{.i32, .i64}` params/results,
    4. Every function `f ∈ m.funcs` uses strictly `{.i32, .i64}` locals, non-empty body, and
       satisfies `isTierATickWasmList m.funcs.length f.body` (closing ALL `.call` callee escapes!). -/
def isTierATickSimModule (m : WasmModule) : Bool :=
  checkStaticModuleV2 m &&
  !m.funcs.isEmpty &&
  m.exports.any (fun e => e.kind == .func) &&
  m.types.all (fun ft => ft.params.all isTierAWasmValType && ft.results.all isTierAWasmValType) &&
  m.funcs.all (fun f =>
    f.locals.all isTierAWasmValType &&
    !f.body.isEmpty &&
    isTierATickWasmList m.funcs.length f.body)

-- ============================================================================
-- Section 2: Confirmed-Horizon `N`-Peer Rollback Convergence Semantics
-- ============================================================================

/-- Authenticated peer input packet `(tick, peerId, actionWord, authTag)`. -/
structure PeerInput where
  tick       : Nat
  peerId     : Nat
  actionWord : BitVec 32
  authTag    : BitVec 64
  deriving DecidableEq, BEq

/-- Deterministic timeout-default input word (`0#32`) when `T_head - T_conf == D_max`. -/
def defaultTimeoutActionWord : BitVec 32 := 0#32

/-- Checks that every `(peerId, tick)` pair in `log` has strictly one unique payload
    (non-equivocating authenticated peer inputs!). -/
def nonEquivocating (log : List PeerInput) : Bool :=
  log.all fun p1 =>
    log.all fun p2 =>
      !(p1.tick == p2.tick && p1.peerId == p2.peerId) ||
      (p1.actionWord == p2.actionWord && p1.authTag == p2.authTag)

/-- Looks up the input action word for `(tick, peerId)` in `log`, defaulting to `0#32` on timeout. -/
def lookupPeerAction (log : List PeerInput) (tick peerId : Nat) : BitVec 32 :=
  match log.find? (fun p => p.tick == tick && p.peerId == peerId) with
  | some pkt => pkt.actionWord
  | none     => defaultTimeoutActionWord

/-- Checks whether `(tick, peerId)` has an explicit confirmed packet in `log`. -/
def hasPeerPacket (log : List PeerInput) (tick peerId : Nat) : Bool :=
  log.any (fun p => p.tick == tick && p.peerId == peerId)

/-- Checks whether ALL `N` peers have confirmed inputs at `tick`. -/
def tickAllPeersConfirmed (peerCount tick : Nat) (log : List PeerInput) : Bool :=
  decide (peerCount ≥ 1) &&
  (List.range peerCount).all (fun p => hasPeerPacket log tick p)

/-- Checks whether ALL `N` peers have confirmed inputs for every tick `0 ≤ t < targetTick`. -/
def allTicksConfirmedThrough (peerCount targetTick : Nat) (log : List PeerInput) : Bool :=
  (List.range targetTick).all (fun t => tickAllPeersConfirmed peerCount t log)

/-- Extracts the canonical peer-ordered input vector `[a_0, a_1, ..., a_{N-1}]` for `tick`! -/
def canonicalTickInputs (peerCount tick : Nat) (log : List PeerInput) : List (BitVec 32) :=
  (List.range peerCount).map (fun p => lookupPeerAction log tick p)

/-- Concrete deterministic Tier A single-tick simulation step over `SIM` word image `mem`:
    mixes `tick` and canonical peer-ordered `inputs` into every `SIM` word using wrapping
    integer arithmetic + XOR + bit-rotations (zero float nondeterminism!). -/
def canonicalTickSimStep (mem : List (BitVec 32)) (tick : Nat) (inputs : List (BitVec 32)) :
    List (BitVec 32) :=
  let tickMix : BitVec 32 := BitVec.ofNat 32 (tick * 0x9E3779B9 + 1)
  let inFold : BitVec 32 :=
    inputs.foldl (fun acc w => ((acc <<< 5) ||| (acc >>> 27)) ^^^ (w + 0x7F4A7C15#32)) tickMix
  (List.range mem.length).map fun idx =>
    let cur := mem.getD idx 0#32
    let idxMix := BitVec.ofNat 32 (idx * 0x85EBCA6B + 0xC2B2AE35)
    ((cur + inFold) ^^^ idxMix) + (cur >>> 3)

/-- Exact 128-bit `SIM_HASH` over a `SIM` memory word image via Epoch 2 `SimRollback.foldHash`! -/
def wordHashFn (idx : Nat) (v : BitVec 32) : BitVec 128 :=
  let lo64 : BitVec 64 := BitVec.ofNat 64 ((idx + 1) * 0x9E3779B97F4A7C15 ^^^ (v.toNat * 0xBF58476D1CE4E5B9))
  let hi64 : BitVec 64 := BitVec.ofNat 64 ((idx * 0x94D049BB133111EB) + (v.toNat * 0x2545F4914F6CDD1D) + 1)
  (hi64.zeroExtend 128 <<< 64) ||| lo64.zeroExtend 128

def computeSimImageHash (mem : List (BitVec 32)) : BitVec 128 :=
  foldHash wordHashFn (fun i => mem.getD i 0#32) mem.length

/-- Replays `count` ticks starting at `startTick` from `baseMem` using canonical peer-ordered inputs. -/
def replayTicks (baseMem : List (BitVec 32)) (peerCount startTick : Nat) :
    Nat → List PeerInput → List (BitVec 32)
  | 0, _ => baseMem
  | k + 1, log =>
    let nextMem := canonicalTickSimStep baseMem startTick (canonicalTickInputs peerCount startTick log)
    replayTicks nextMem peerCount (startTick + 1) k log

/-- Live confirmed-horizon rollback peer state:
    - `confirmedMem` lives in Epoch 2's locked `256 KiB` `snap_confirmed` region (`0x140000`),
    - `headMem` lives in `256 KiB` `SIM` (`0x040000`),
    - `confirmedTick ≤ headTick ≤ confirmedTick + netcodeMaxSpecDepth` (`D_max = 16`). -/
structure RollbackPeerState where
  peerCount     : Nat
  confirmedTick : Nat
  headTick      : Nat
  confirmedMem  : List (BitVec 32)
  headMem       : List (BitVec 32)
  inputLog      : List PeerInput
  deriving DecidableEq, BEq

/-- Well-formedness invariant on `RollbackPeerState`:
    bounds `peerCount ∈ [1..16]`, `confirmedTick ≤ headTick ≤ confirmedTick + 16`, non-empty
    equal-length `SIM`/`snap_confirmed` images, non-equivocating authenticated packets, and
    strict future-tick circular-ring window (`tick < confirmedTick + 64`)! -/
def RollbackPeerState.wf (st : RollbackPeerState) : Bool :=
  decide (st.peerCount ≥ 1) &&
  decide (st.peerCount ≤ netcodeMaxPeers) &&
  decide (st.confirmedTick ≤ st.headTick) &&
  decide (st.headTick - st.confirmedTick ≤ netcodeMaxSpecDepth) &&
  !st.confirmedMem.isEmpty &&
  st.confirmedMem.length == st.headMem.length &&
  nonEquivocating st.inputLog &&
  st.inputLog.all (fun p =>
    decide (p.peerId < st.peerCount) &&
    p.authTag != 0#64 &&
    decide (p.tick < st.confirmedTick + netcodeMaxInputRingTicks))

def initRollbackPeer (peerCount : Nat) (initMem : List (BitVec 32)) : RollbackPeerState := {
  peerCount     := peerCount
  confirmedTick := 0
  headTick      := 0
  confirmedMem  := initMem
  headMem       := initMem
  inputLog      := []
}

/-- Advances `confirmedTick` and checkpoints `snap_confirmed` (`confirmedMem`) across consecutive
    fully-confirmed ticks (bounded by `fuel` steps). -/
def advanceConfirmedHorizon : Nat → RollbackPeerState → RollbackPeerState
  | 0, st => st
  | fuel + 1, st =>
    if st.confirmedTick < st.headTick && tickAllPeersConfirmed st.peerCount st.confirmedTick st.inputLog then
      let nextConf := canonicalTickSimStep st.confirmedMem st.confirmedTick
        (canonicalTickInputs st.peerCount st.confirmedTick st.inputLog)
      advanceConfirmedHorizon fuel { st with
        confirmedTick := st.confirmedTick + 1
        confirmedMem  := nextConf
      }
    else st

/-- Delivers one network packet to a peer:
    1. Rejects ill-formed peer state, invalid `peerId >= peerCount`, unauthenticated `authTag == 0`,
       or future-tick ring wraparound (`pkt.tick ≥ confirmedTick + 64`)!
    2. Exact duplicate-packet idempotence: if `(pkt.tick, pkt.peerId)` is already in `inputLog`,
       returns `some st` UNCHANGED (zero double-apply, zero `inputLog` growth, zero wasted replay)
       when payload+tag match, or `none` on equivocation!
    3. Rejects missing late packets behind the sealed `confirmedTick`.
    4. Prepends new packet; if `pkt.tick < st.headTick`, rolls back to `confirmedMem` (`snap_confirmed`)
       and replays `[confirmedTick .. headTick)` in canonical peer order `0 .. N - 1`, then advances
       `confirmedTick` & `confirmedMem` across any newly complete horizon ticks! -/
def deliverPacket (st : RollbackPeerState) (pkt : PeerInput) : Option RollbackPeerState :=
  if !st.wf || pkt.peerId ≥ st.peerCount || pkt.authTag == 0#64 ||
     pkt.tick ≥ st.confirmedTick + netcodeMaxInputRingTicks then none
  else
    match st.inputLog.find? (fun q => q.tick == pkt.tick && q.peerId == pkt.peerId) with
    | some old =>
      if old.actionWord == pkt.actionWord && old.authTag == pkt.authTag then some st
      else none
    | none =>
      if pkt.tick < st.confirmedTick then none
      else
        let log' := pkt :: st.inputLog
        let replayedHead :=
          if pkt.tick < st.headTick then
            replayTicks st.confirmedMem st.peerCount st.confirmedTick (st.headTick - st.confirmedTick) log'
          else st.headMem
        let st1 : RollbackPeerState := { st with headMem := replayedHead, inputLog := log' }
        some (advanceConfirmedHorizon (st1.headTick - st1.confirmedTick + 1) st1)

/-- Advances peer `headTick` by one tick, enforcing `st.wf` and the `D_max = 16` freeze cap!
    Returns `none` if `st` is ill-formed or already frozen at `headTick - confirmedTick ≥ D_max`. -/
def stepPeerHead (st : RollbackPeerState) : Option RollbackPeerState :=
  if !st.wf then none
  else
    let stAdv := advanceConfirmedHorizon (st.headTick - st.confirmedTick + 1) st
    if stAdv.headTick - stAdv.confirmedTick ≥ netcodeMaxSpecDepth then none
    else
      let nextHead := canonicalTickSimStep stAdv.headMem stAdv.headTick
        (canonicalTickInputs stAdv.peerCount stAdv.headTick stAdv.inputLog)
      let st1 := { stAdv with headTick := stAdv.headTick + 1, headMem := nextHead }
      some (advanceConfirmedHorizon (st1.headTick - st1.confirmedTick + 1) st1)

/-- Delivers a batch of packets in arbitrary arrival order, then advances to `targetTick`. -/
def runPeerSchedule (peerCount targetTick : Nat) (initMem : List (BitVec 32))
    (schedule : List (Option PeerInput)) : Option RollbackPeerState :=
  let rec go (st : RollbackPeerState) : List (Option PeerInput) → Option RollbackPeerState
    | [] =>
      let rec finish (rem : Nat) (cur : RollbackPeerState) : Option RollbackPeerState :=
        match rem with
        | 0 => some (advanceConfirmedHorizon (cur.headTick - cur.confirmedTick + 1) cur)
        | k + 1 =>
          if cur.headTick < targetTick then
            match stepPeerHead cur with
            | some nxt => finish k nxt
            | none => none
          else some (advanceConfirmedHorizon (cur.headTick - cur.confirmedTick + 1) cur)
      finish (targetTick + 1) st
    | some pkt :: rest =>
      match deliverPacket st pkt with
      | some nxt => go nxt rest
      | none => none
    | none :: rest =>
      if st.headTick < targetTick then
        match stepPeerHead st with
        | some nxt => go nxt rest
        | none => none
      else go st rest
  if peerCount == 0 || peerCount > netcodeMaxPeers || initMem.isEmpty || targetTick == 0 then none
  else go (initRollbackPeer peerCount initMem) schedule

/-- Verifies non-vacuous bit-exact rollback convergence between two peers experiencing DIFFERENT
    packet arrival orders / speculative rollbacks (`schedA` vs `schedB`):
    requires `targetTick ≥ 1`, `!initMem.isEmpty`, non-equivocation, full confirmation through
    `targetTick`, bit-identical `confirmedMem` & `headMem`, and bit-identical 128-bit `SIM_HASH`! -/
def checkTwoPeerConvergence (peerCount targetTick : Nat) (initMem : List (BitVec 32))
    (schedA schedB : List (Option PeerInput)) : Bool :=
  if targetTick == 0 || initMem.isEmpty then false
  else
    match runPeerSchedule peerCount targetTick initMem schedA,
          runPeerSchedule peerCount targetTick initMem schedB with
    | some stA, some stB =>
      let allPackets := stA.inputLog ++ stB.inputLog
      nonEquivocating allPackets &&
      decide (stA.headTick = targetTick) &&
      decide (stB.headTick = targetTick) &&
      decide (stA.confirmedTick = targetTick) &&
      decide (stB.confirmedTick = targetTick) &&
      stA.confirmedMem == stB.confirmedMem &&
      stA.headMem == stB.headMem &&
      stA.headMem == stA.confirmedMem &&
      computeSimImageHash stA.headMem == computeSimImageHash stB.headMem
    | _, _ => false

/-- Operational rollback consistency invariant anchored to `initMem`:
    `confirmedMem` and `headMem` ALWAYS equal exact canonical `replayTicks` from `initMem`! -/
def RollbackStateConsistent (initMem : List (BitVec 32)) (st : RollbackPeerState) : Prop :=
  st.wf = true ∧
  allTicksConfirmedThrough st.peerCount st.confirmedTick st.inputLog = true ∧
  st.confirmedMem = replayTicks initMem st.peerCount 0 st.confirmedTick st.inputLog ∧
  st.headMem = replayTicks initMem st.peerCount 0 st.headTick st.inputLog

-- ============================================================================
-- Section 3: Pure-`.wrela` Proof-Carrying `WTZ3` Spell Policy Contract
-- ============================================================================

def maxSpellCastTimeUs : Nat := 500       -- strict `< 500 us` (`< 0.5 ms`) in V8 AOT WASM!
def maxSpellUtteranceLen : Nat := 8       -- bounded utterance length for O(1) CYK `< 0.5 ms`
def maxSpellTokenId : Nat := 64           -- valid non-zero lexicon token IDs `1..64`
def maxSpellCounterHops : Nat := 8        -- hard spec ceiling on BFS counter-spell reachability
def maxSpellEnergyQ16 : Int := 100 * 65536 -- hard spec ceiling on Q16 fixed-point spell energy

/-- Structured cast-time `WTZ3` spell submission verified directly via Pure-Kernel `cykCountParses`,
    `everyStrikeCounterable`, energy conservation, and `DeckWasm.validWtz3SpellTape`! -/
structure Wtz3SpellSubmission where
  ccgLex                 : List CcgLexEntry
  ccgRules               : List CcgRule
  utteranceTokens        : List Nat
  inputEnergyQ16         : Int
  outputEnergyQ16        : Int
  counterGraph           : SpellCounterGraph
  strikeId               : Nat
  wtz3Cert               : RawCert
  wtz3Words              : List (BitVec 32)
  clientSigningKeysCount : Nat
  runtimeCompilesCount   : Nat
  castTimeUs             : Nat
  deriving DecidableEq, BEq

/-- Enforces ALL Track C5 `WTZ3` spell certification invariants (zero self-reported CYK/BFS counts!):
    1. Bounded non-empty valid utterance (`1..8` tokens in `1..64`) with REAL Pure-Kernel CYK
       unambiguity `GameInvariants.cykCountParses sub.ccgLex sub.ccgRules .spell sub.utteranceTokens == 1`,
    2. Bounded energy conservation (`0 < outputEnergyQ16 ≤ inputEnergyQ16 ≤ maxSpellEnergyQ16`),
    3. Real bounded counter-spell reachability (`1 ≤ maxHops ≤ 8`, `strikeId ∈ strikeIds`, and
       `GameInvariants.everyStrikeCounterable sub.counterGraph = true`),
    4. Capability-sandboxed `WTZ3` `FluxV2` tape passing `DeckWasm.validWtz3SpellTape` (`1..260` ops),
    5. Zero client private signing keys (`clientSigningKeysCount == 0`),
    6. Zero runtime shader or WASM compiles (`runtimeCompilesCount == 0`),
    7. Strict cast-time AOT execution budget (`0 < castTimeUs < 500` us)! -/
def checkWtz3SpellPolicy (sub : Wtz3SpellSubmission) : Bool :=
  decide (1 ≤ sub.utteranceTokens.length) &&
  decide (sub.utteranceTokens.length ≤ maxSpellUtteranceLen) &&
  sub.utteranceTokens.all (fun t => decide (1 ≤ t) && decide (t ≤ maxSpellTokenId)) &&
  cykCountParses sub.ccgLex sub.ccgRules .spell sub.utteranceTokens == 1 &&
  decide (0 < sub.outputEnergyQ16) &&
  decide (sub.outputEnergyQ16 ≤ sub.inputEnergyQ16) &&
  decide (sub.inputEnergyQ16 ≤ maxSpellEnergyQ16) &&
  decide (1 ≤ sub.counterGraph.maxHops) &&
  decide (sub.counterGraph.maxHops ≤ maxSpellCounterHops) &&
  sub.counterGraph.strikeIds.contains sub.strikeId &&
  everyStrikeCounterable sub.counterGraph &&
  validWtz3SpellTape sub.wtz3Cert sub.wtz3Words &&
  sub.clientSigningKeysCount == 0 &&
  sub.runtimeCompilesCount == 0 &&
  decide (0 < sub.castTimeUs) &&
  decide (sub.castTimeUs < maxSpellCastTimeUs)

-- ============================================================================
-- Section 4: Certified Multi-GPU Auto-Tuner Contract (`w optimize`)
-- ============================================================================

def autoTuneMaxMdtSlots : Nat := 30
def autoTuneMaxSimMs : Nat := 10            -- strict `< 10 ms` CPU per candidate!
def autoTuneMaxRegressionPct : Nat := 5     -- `<= 5%` max regression across ALL `9/9` GPUs!
def autoTuneMaxRewriteErrMicro : Nat := 1000 -- `<= 1 mm` max Tier C float rewrite error!

/-- Exact canonical `9` hardware GPU profile IDs matching `tools/machines/*.json`! -/
def canonicalAutoTuneGpuIds : List String := [
  "amd_rdna2_handheld",
  "intel_arc_b580",
  "intel_iris_xe",
  "m4_air",
  "m4_pro",
  "nvidia_a100",
  "nvidia_l4",
  "nvidia_rtx4060",
  "nvidia_t4"
]

structure GpuCostPair where
  gpuId       : String
  baselineUs  : Nat
  candidateUs : Nat
  deriving DecidableEq, BEq

def checkGpuNoRegression (p : GpuCostPair) : Bool :=
  !p.gpuId.isEmpty &&
  decide (p.baselineUs > 0) &&
  decide (p.candidateUs > 0) &&
  decide (p.candidateUs * 100 ≤ p.baselineUs * (100 + autoTuneMaxRegressionPct))

private def noDupStrList : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupStrList xs

/-- Structural extractor linking a 4D spatial+temporal float `RvsdgNode` (`param 0..3` only!)
    DIRECTLY to its `FluxDomainExpr` matching `RvsdgCompiler`'s exact semantics (incl. `sminF32`
    requiring `kImm == 0x0380#13`, zero wildcards!). -/
def rvsdgToFluxDomainExpr? : RvsdgNode → Option FluxDomainExpr
  | .simple op args =>
    match op with
    | .param idx =>
      match args with
      | [] => if idx < 4 then some (.var idx) else none
      | _ => none
    | .litF12 imm =>
      match args with
      | [] => some (.constF12 imm)
      | _ => none
    | .prim pop =>
      match pop with
      | .addF32 =>
        match args with
        | [a, b] => do some (.add (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b))
        | _ => none
      | .subF32 =>
        match args with
        | [a, b] => do some (.sub (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b))
        | _ => none
      | .mulF32 =>
        match args with
        | [a, b] => do some (.mul (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b))
        | _ => none
      | .minF32 =>
        match args with
        | [a, b] => do some (.minE (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b))
        | _ => none
      | .maxF32 =>
        match args with
        | [a, b] => do some (.maxE (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b))
        | _ => none
      | .absF32 =>
        match args with
        | [a] => (rvsdgToFluxDomainExpr? a).map .absE
        | _ => none
      | .sqrtF32 =>
        match args with
        | [a] => (rvsdgToFluxDomainExpr? a).map .sqrtE
        | _ => none
      | .norm3F32 =>
        match args with
        | [x, y, z] => do
          some (.norm3E (← rvsdgToFluxDomainExpr? x) (← rvsdgToFluxDomainExpr? y) (← rvsdgToFluxDomainExpr? z))
        | _ => none
      | .sminF32 =>
        match args with
        | [a, b, .simple (.litF12 kImm) []] =>
          if kImm == 0x0380#13 then do
            some (.sminE (← rvsdgToFluxDomainExpr? a) (← rvsdgToFluxDomainExpr? b) 0x0380#13)
          else none
        | _ => none
      | .addI64 | .subI64 | .mulI64 | .minI64 | .maxI64
      | .addU32 | .subU32 | .mulU32 | .polarWaveF32
      | .eqOp | .ltI64 | .leI64 | .andBool | .orBool | .notBool
      | .slp4SumI64 | .slp4MinI64 | .slp4MaxI64 => none
    | .litI64 _ | .litU32 _ | .litBool _ | .litEnum _
    | .mkStruct | .proj _ | .simLoad _ | .simStore _ | .outboxEmit _
    | .letIn _ | .seq => none
  | .gamma _ _ _ | .theta _ _ _ _ _ | .lambda _ _ _ _ => none

/-- Auto-tuner candidate with ZERO unlinked `fieldExpr` field: `FieldCert` runs DIRECTLY on
    `rvsdgToFluxDomainExpr? afterNode`! -/
structure AutoTuneCandidate where
  sceneId         : Nat
  tyEnvList       : List FullCoreTy
  beforeNode      : RvsdgNode
  afterNode       : RvsdgNode
  rewriteCert     : RvsdgRewriteCert
  fieldBox        : DomainBox4
  foldedLipScale? : Option (BitVec 13)
  mdtSlotsUsed    : Nat
  simTimeMs       : Nat
  gpuCosts        : List GpuCostPair

/-- Checks that a 4D interval list encloses all 4 coordinates `(x, y, z, t)` of `box`. -/
def domainBoxCovers4 (ds : List MicroInterval) (box : DomainBox4) : Bool :=
  match ds with
  | dx :: dy :: dz :: dt :: _ =>
    dx.valid && dy.valid && dz.valid && dt.valid &&
    decide (dx.lo ≤ box.xLo) && decide (box.xHi ≤ dx.hi) &&
    decide (dy.lo ≤ box.yLo) && decide (box.yHi ≤ dy.hi) &&
    decide (dz.lo ≤ box.zLo) && decide (box.zHi ≤ dz.hi) &&
    decide (dt.lo ≤ box.tLo) && decide (box.tHi ≤ dt.hi)
  | _ => false

-- Computes a certified total-error upper bound (in micro-units) over the FULL `fieldBox`:
-- - `.tierA _` contributes `0`,
-- - `.tierC fc` requires `domainBoxCovers4 fc.domainBox box` and contributes `fc.maxErrMicro`,
-- - `.trans mid c1 c2` requires `(rvsdgToFluxDomainExpr? mid).isSome` (closing `param >= 4` on `mid`!)
--   and SUMS `e1 + e2` (closing unbounded `.trans` drift!),
-- - `.congSimple op cs`: propagates error ONLY through provably 1-Lipschitz ops (`addF32`/`subF32` -> `e1 + e2`,
--   `norm3F32` -> `e1 + e2 + e3`, `minF32`/`maxF32` -> `max e1 e2`, `sminF32` -> `max e1 e2` when `e3 = 0`,
--   `absF32` -> `e1`); ALL amplifying / non-1-Lipschitz ops (`mulF32`, `sqrtF32`, etc.) and `.congGamma`
--   require zero child error (`all (· == 0)`)!
mutual
def rewriteCertTotalErrMicro? (box : DomainBox4) : RvsdgRewriteCert → Option Nat
  | .tierA _ => some 0
  | .tierC fc =>
    if domainBoxCovers4 fc.domainBox box then some fc.maxErrMicro else none
  | .trans mid c1 c2 =>
    if (rvsdgToFluxDomainExpr? mid).isSome then
      match rewriteCertTotalErrMicro? box c1, rewriteCertTotalErrMicro? box c2 with
      | some e1, some e2 => some (e1 + e2)
      | _, _ => none
    else none
  | .congSimple op cs =>
    match rewriteCertListErrs? box cs with
    | none => none
    | some errs =>
      match op with
      | .prim pop =>
        match pop with
        | .addF32 | .subF32 =>
          match errs with
          | [e1, e2] => some (e1 + e2)
          | _ => none
        | .norm3F32 =>
          match errs with
          | [e1, e2, e3] => some (e1 + e2 + e3)
          | _ => none
        | .minF32 | .maxF32 =>
          match errs with
          | [e1, e2] => some (max e1 e2)
          | _ => none
        | .sminF32 =>
          match errs with
          | [e1, e2, e3] => if e3 == 0 then some (max e1 e2) else none
          | _ => none
        | .absF32 =>
          match errs with
          | [e1] => some e1
          | _ => none
        | .mulF32 | .sqrtF32 | .polarWaveF32
        | .addI64 | .subI64 | .mulI64 | .minI64 | .maxI64
        | .addU32 | .subU32 | .mulU32
        | .eqOp | .ltI64 | .leI64 | .andBool | .orBool | .notBool
        | .slp4SumI64 | .slp4MinI64 | .slp4MaxI64 =>
          if errs.all (· == 0) then some 0 else none
      | .litI64 _ | .litU32 _ | .litBool _ | .param _ | .litEnum _ | .litF12 _
      | .mkStruct | .proj _ | .simLoad _ | .simStore _ | .outboxEmit _ | .letIn _ | .seq =>
        if errs.all (· == 0) then some 0 else none
  | .congGamma c t e =>
    match rewriteCertTotalErrMicro? box c, rewriteCertTotalErrMicro? box t, rewriteCertTotalErrMicro? box e with
    | some 0, some 0, some 0 => some 0
    | _, _, _ => none

def rewriteCertListErrs? (box : DomainBox4) : List RvsdgRewriteCert → Option (List Nat)
  | [] => some []
  | c :: cs =>
    match rewriteCertTotalErrMicro? box c, rewriteCertListErrs? box cs with
    | some e, some es => some (e :: es)
    | _, _ => none
end

/-- Checks that `rewriteCert` has a certified cumulative total error `≤ maxErrCap` over `box`
    (zero amplifying-op bypass, zero `.trans` drift, zero out-of-box `mid` parameters!). -/
def rewriteCertCoversFieldBox (box : DomainBox4) (maxErrCap : Nat) (cert : RvsdgRewriteCert) : Bool :=
  match rewriteCertTotalErrMicro? box cert with
  | some totalErr => decide (totalErr ≤ maxErrCap)
  | none => false

/-- Verifies a multi-GPU auto-tune candidate:
    1. Valid `sceneId > 0`, non-degenerate spatial `fieldBox` (`xLo < xHi ∧ yLo < yHi ∧ zLo < zHi`),
       non-trivial rewrite (`beforeNode != afterNode`, rejecting `.refl` no-ops!), strict `.tyF32`
       typing on both `beforeNode` and `afterNode`, AND both `beforeNode` and `afterNode` are
       closed 4D spatial+temporal `FluxDomainExpr`s (`param < 4`, `sminF32 kImm == 0x0380#13`),
    2. Semantic rewrite equivalence passes Track C1 `checkRvsdgRewriteCert` AND cumulative total
       rewrite error `rewriteCertTotalErrMicro? cand.fieldBox cand.rewriteCert ≤ 1000` (`1 mm`),
    3. Visual safety: `rvsdgToFluxDomainExpr? cand.afterNode = some fe` AND `checkFieldCert fe` passes!
    4. Hardware caps: `mdtSlotsUsed ≤ 30` AND strict `0 < simTimeMs < 10` ms,
    5. Covers EXACTLY the `9/9` canonical `tools/machines/*.json` GPU IDs with zero duplicates or extras,
    6. Every GPU satisfies `<= 5%` max regression (`candidateUs * 100 ≤ baselineUs * 105`),
    7. Strict Pareto dominance on `(m4_air, amd_rdna2_handheld)`! -/
def checkAutoTuneCandidate (cand : AutoTuneCandidate) : Bool :=
  let tyEnv : Nat → FullCoreTy := fun i => cand.tyEnvList.getD i .tyF32
  let boxNonDeg := decide (cand.fieldBox.xLo < cand.fieldBox.xHi) &&
                   decide (cand.fieldBox.yLo < cand.fieldBox.yHi) &&
                   decide (cand.fieldBox.zLo < cand.fieldBox.zHi)
  let nonNoOp := decide (cand.sceneId > 0) && boxNonDeg &&
                 !(rvsdgNodeBeq cand.beforeNode cand.afterNode) &&
                 inferRvsdgTy tyEnv cand.beforeNode == some .tyF32 &&
                 inferRvsdgTy tyEnv cand.afterNode == some .tyF32 &&
                 (rvsdgToFluxDomainExpr? cand.beforeNode).isSome
  let rwOk := checkRvsdgRewriteCert tyEnv cand.rewriteCert cand.beforeNode cand.afterNode &&
              rewriteCertCoversFieldBox cand.fieldBox autoTuneMaxRewriteErrMicro cand.rewriteCert
  let fldOk :=
    match rvsdgToFluxDomainExpr? cand.afterNode with
    | some fe => checkFieldCert fe cand.fieldBox cand.foldedLipScale?
    | none => false
  let capsOk := decide (cand.mdtSlotsUsed ≤ autoTuneMaxMdtSlots) &&
                decide (0 < cand.simTimeMs) &&
                decide (cand.simTimeMs < autoTuneMaxSimMs)
  let ids := cand.gpuCosts.map (fun g => g.gpuId)
  let gpusOk := ids.length == canonicalAutoTuneGpuIds.length &&
                noDupStrList ids &&
                canonicalAutoTuneGpuIds.all (fun req => ids.contains req) &&
                cand.gpuCosts.all checkGpuNoRegression
  let m4Opt := cand.gpuCosts.find? (fun g => g.gpuId == "m4_air")
  let rdnaOpt := cand.gpuCosts.find? (fun g => g.gpuId == "amd_rdna2_handheld")
  let paretoOk :=
    match m4Opt, rdnaOpt with
    | some m4, some rdna =>
      decide (m4.candidateUs ≤ m4.baselineUs) &&
      decide (rdna.candidateUs ≤ rdna.baselineUs) &&
      (decide (m4.candidateUs < m4.baselineUs) || decide (rdna.candidateUs < rdna.baselineUs))
    | _, _ => false
  nonNoOp && rwOk && fldOk && capsOk && gpusOk && paretoOk

-- ============================================================================
-- Section 5: Production Implementation Interface & `VerifiedNetcode` Contract
-- ============================================================================

structure NetcodeImpl where
  prodMemConfig        : NetcodeMemoryConfig
  prodTickWasm         : WasmModule
  validateMemoryConfig : NetcodeMemoryConfig → Bool
  validateTickWasm     : WasmModule → Bool
  deliver              : RollbackPeerState → PeerInput → Option RollbackPeerState
  stepHead             : RollbackPeerState → Option RollbackPeerState
  checkConvergence     : Nat → Nat → List (BitVec 32) → List (Option PeerInput) → List (Option PeerInput) → Bool
  certifySpell         : Wtz3SpellSubmission → Bool
  certifyAutoTune      : AutoTuneCandidate → Bool
  observeRollback      : RollbackPeerState → GenesisObs

/-- Full Epoch 3 Track C5 production verification contract:
    proves production memory & `tick_sim` WASM validity, sandbox containment, operational rollback
    invariant preservation across `deliver` & `stepHead`, duplicate-packet idempotence, **universal
    online schedule-order rollback convergence** (`stA.confirmedMem = stB.confirmedMem ∧ stA.headMem
    = stB.headMem ∧ SIM_HASH_A = SIM_HASH_B` WITHOUT assuming `checkTwoPeerConvergence = true`!),
    real CYK/BFS/energy/`WTZ3` spell soundness, real 9-GPU + linked `FieldCert` auto-tune soundness,
    and full `GenesisObs` determinism! -/
structure VerifiedNetcode (impl : NetcodeImpl) : Prop where
  mem_cfg_matches      : ∀ cfg, impl.validateMemoryConfig cfg = cfg.valid
  prod_mem_valid       : impl.validateMemoryConfig impl.prodMemConfig = true
  mem_sandbox_disjoint : ∀ cfg, impl.validateMemoryConfig cfg = true →
      netcodeScratchRegionLo ≤ cfg.inputRingBase ∧
      cfg.inputRingBase + cfg.inputRingBytes ≤ netcodeScratchRegionHi ∧
      cfg.layout.snapBase + 4 * cfg.layout.simBytes ≤ netcodeScratchRegionLo ∧
      cfg.layout.simBase + cfg.layout.simBytes ≤ cfg.layout.undoRingBase
  tick_wasm_matches    : ∀ m, impl.validateTickWasm m = isTierATickSimModule m
  prod_wasm_valid      : impl.validateTickWasm impl.prodTickWasm = true
  deliver_matches      : ∀ st pkt, impl.deliver st pkt = deliverPacket st pkt
  step_head_matches    : ∀ st, impl.stepHead st = stepPeerHead st
  conv_matches         : ∀ n t m sA sB, impl.checkConvergence n t m sA sB = checkTwoPeerConvergence n t m sA sB
  /-- Operational Invariant Preservation for `impl.deliver` and `impl.stepHead`! -/
  deliver_preserves    : ∀ initMem st pkt st',
      RollbackStateConsistent initMem st →
      impl.deliver st pkt = some st' →
      RollbackStateConsistent initMem st'
  step_head_preserves  : ∀ initMem st st',
      RollbackStateConsistent initMem st →
      impl.stepHead st = some st' →
      RollbackStateConsistent initMem st'
  /-- Exact Duplicate-Packet Idempotence (zero double-apply / zero `inputLog` growth)! -/
  deliver_dup_idemp    : ∀ st pkt,
      st.wf = true → pkt ∈ st.inputLog → impl.deliver st pkt = some st
  /-- **Universal Online Schedule-Order Rollback Convergence Theorem** (NOT a tautology!):
      For ANY non-empty `initMem`, ANY `peerCount`, ANY `targetTick ≥ 1`, and ANY two arbitrary
      packet-arrival/speculation schedules `schedA`, `schedB` whose `runPeerSchedule` reaches
      confirmed `targetTick` with non-equivocating combined logs, BOTH peers compute bit-identical
      `snap_confirmed` (`confirmedMem`), bit-identical `SIM` (`headMem`), and bit-identical 128-bit
      `SIM_HASH`! -/
  online_rollback_converges : ∀ (peerCount targetTick : Nat) (initMem : List (BitVec 32))
      (schedA schedB : List (Option PeerInput)) (stA stB : RollbackPeerState),
      runPeerSchedule peerCount targetTick initMem schedA = some stA →
      runPeerSchedule peerCount targetTick initMem schedB = some stB →
      nonEquivocating (stA.inputLog ++ stB.inputLog) = true →
      stA.confirmedTick = targetTick → stB.confirmedTick = targetTick →
      stA.headTick = targetTick → stB.headTick = targetTick →
      stA.confirmedMem = stB.confirmedMem ∧
      stA.headMem = stB.headMem ∧
      computeSimImageHash stA.headMem = computeSimImageHash stB.headMem
  spell_matches        : ∀ sub, impl.certifySpell sub = checkWtz3SpellPolicy sub
  spell_sound          : ∀ sub, impl.certifySpell sub = true →
      1 ≤ sub.utteranceTokens.length ∧ sub.utteranceTokens.length ≤ maxSpellUtteranceLen ∧
      cykCountParses sub.ccgLex sub.ccgRules .spell sub.utteranceTokens = 1 ∧
      0 < sub.outputEnergyQ16 ∧ sub.outputEnergyQ16 ≤ sub.inputEnergyQ16 ∧
      sub.inputEnergyQ16 ≤ maxSpellEnergyQ16 ∧
      1 ≤ sub.counterGraph.maxHops ∧ sub.counterGraph.maxHops ≤ maxSpellCounterHops ∧
      sub.counterGraph.strikeIds.contains sub.strikeId = true ∧
      everyStrikeCounterable sub.counterGraph = true ∧
      validWtz3SpellTape sub.wtz3Cert sub.wtz3Words = true ∧
      sub.clientSigningKeysCount = 0 ∧ sub.runtimeCompilesCount = 0 ∧
      0 < sub.castTimeUs ∧ sub.castTimeUs < maxSpellCastTimeUs
  autotune_matches     : ∀ cand, impl.certifyAutoTune cand = checkAutoTuneCandidate cand
  autotune_sound       : ∀ cand, impl.certifyAutoTune cand = true →
      cand.sceneId > 0 ∧
      rvsdgNodeBeq cand.beforeNode cand.afterNode = false ∧
      checkRvsdgRewriteCert (fun i => cand.tyEnvList.getD i .tyF32) cand.rewriteCert cand.beforeNode cand.afterNode = true ∧
      rewriteCertCoversFieldBox cand.fieldBox autoTuneMaxRewriteErrMicro cand.rewriteCert = true ∧
      (∃ fe, rvsdgToFluxDomainExpr? cand.afterNode = some fe ∧ checkFieldCert fe cand.fieldBox cand.foldedLipScale? = true) ∧
      cand.mdtSlotsUsed ≤ autoTuneMaxMdtSlots ∧
      0 < cand.simTimeMs ∧ cand.simTimeMs < autoTuneMaxSimMs ∧
      cand.gpuCosts.length = canonicalAutoTuneGpuIds.length ∧
      noDupStrList (cand.gpuCosts.map (fun g => g.gpuId)) = true ∧
      (∀ req ∈ canonicalAutoTuneGpuIds, (cand.gpuCosts.map (fun g => g.gpuId)).contains req = true) ∧
      (∀ g ∈ cand.gpuCosts, g.baselineUs > 0 ∧ g.candidateUs > 0 ∧ g.candidateUs * 100 ≤ g.baselineUs * 105) ∧
      (∃ m4 rdna,
        cand.gpuCosts.find? (fun g => g.gpuId == "m4_air") = some m4 ∧
        cand.gpuCosts.find? (fun g => g.gpuId == "amd_rdna2_handheld") = some rdna ∧
        m4.candidateUs ≤ m4.baselineUs ∧ rdna.candidateUs ≤ rdna.baselineUs ∧
        (m4.candidateUs < m4.baselineUs ∨ rdna.candidateUs < rdna.baselineUs))
  obs_det              : ∀ st,
      ExactBitDet (fun s : RollbackPeerState => (impl.observeRollback s).outputWords)
                  (fun s : RollbackPeerState => s.headMem) ∧
      (impl.observeRollback st).simHash = computeSimImageHash st.headMem ∧
      (impl.observeRollback st).stepsUsed = st.headTick ∧
      (impl.observeRollback st).vramDisjoint = st.wf ∧
      (impl.observeRollback st).enclosureValid = st.wf

-- ============================================================================
-- Section 6: Positive Controls & All `3` Isolated Section 6.2 Negative Witnesses
-- ============================================================================

def canonicalNetcodeMemCfg : NetcodeMemoryConfig := {
  layout            := canonicalEpoch2Layout
  inputRingBase     := 0x250000 -- strictly inside `SCRATCH` `[0x250000, 0x260000)`!
  inputRingBytes    := 16384    -- `<= 16 KiB` (`0x250000 + 0x4000 = 0x254000 <= 0x260000`)
  inputRingTicks    := 64
  peerCount         := 4
  maxSpecDepth      := 16
  undoRingIntraTick := true
}

/-- Production AOT `tick_sim` WASM module sharing Epoch 2 `deck.memory` (64 pages = 4 MiB)! -/
def canonicalTickSimWasm : WasmModule := {
  types       := [{ params := [.i32], results := [.i32] }]
  imports     := [{ modName := "deck", fieldName := "memory", kind := .mem epoch2FixedPages epoch2FixedPages }]
  funcs       := [{
    typeIdx := 0
    locals  := [.i32]
    body    := [.localGet 0, .i32Const 1#32, .i32Add, .localTee 1, .ret]
  }]
  hasLocalMem := false
  memMinPages := 0
  memMaxPages := 0
  hasTable    := false
  tableMin    := 0
  tableMax    := 0
  exports     := [{ name := "tick_sim", kind := .func, idx := 0 }]
}

private def sampleWtz3Word : BitVec 32 :=
  encodeFluxV2Word { op := .i32Add4, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 1#3, bcastB := .xyzw, imm13 := 0#13 }

private def sampleWtz3Words : List (BitVec 32) := [
  sampleWtz3Word,
  encodeFluxV2Word { op := .storeOut, rawBit := false, toAcc := true, dst := 0#3, ra := 0#3, rb := 0#3, bcastB := .xyzw, imm13 := 0#13 }
]

private def sampleRawCert : RawCert := {
  inputsFinite      := true
  hasDivOp          := false
  divisorInterval   := { lo := 1000000, hi := 2000000, finite := true }
  domainsValid      := true
  outputsFinite     := true
  hasExitNegZeroCan := true
}

private def validSpellSub : Wtz3SpellSubmission := {
  ccgLex                 := canonicalCcgLex
  ccgRules               := canonicalCcgRules
  utteranceTokens        := [1, 3]
  inputEnergyQ16         := 12 * 65536
  outputEnergyQ16        := 12 * 65536
  counterGraph           := canonicalCounterGraph
  strikeId               := 10
  wtz3Cert               := sampleRawCert
  wtz3Words              := sampleWtz3Words
  clientSigningKeysCount := 0
  runtimeCompilesCount   := 0
  castTimeUs             := 120
}

private def validFieldBox : DomainBox4 := {
  xLo := -1000000, xHi := 1000000
  yLo := -1000000, yHi := 1000000
  zLo := -1000000, zHi := 1000000
  tLo := 0,        tHi := 1000000
}

private def fullBoxIntervals4 : List MicroInterval := [
  { lo := -1000000, hi := 1000000, finite := true },
  { lo := -1000000, hi := 1000000, finite := true },
  { lo := -1000000, hi := 1000000, finite := true },
  { lo := 0,        hi := 1000000, finite := true }
]

/-- Genuine full-box constant-folding float rewrite: `x + (0.0 + 0.0) -> x + 0.0`! -/
private def sampleFloatBefore : RvsdgNode :=
  .simple (.prim .addF32) [
    .simple (.param 0) [],
    .simple (.prim .addF32) [.simple (.litF12 0#13) [], .simple (.litF12 0#13) []]
  ]

private def sampleFloatAfter : RvsdgNode :=
  .simple (.prim .addF32) [.simple (.param 0) [], .simple (.litF12 0#13) []]

private def sampleTierCCert : TierCFloatRewriteCert := {
  domainBox   := fullBoxIntervals4
  lhsInterval := { lo := 0, hi := 0, finite := true }
  rhsInterval := { lo := 0, hi := 0, finite := true }
  maxErrMicro := 1
}

private def sampleCongCert : RvsdgRewriteCert :=
  .congSimple (.prim .addF32) [.tierA .refl, .tierC sampleTierCCert]

private def validGpuCosts9 : List GpuCostPair := [
  { gpuId := "amd_rdna2_handheld", baselineUs := 4200, candidateUs := 3950 },
  { gpuId := "intel_arc_b580",     baselineUs := 1200, candidateUs := 1180 },
  { gpuId := "intel_iris_xe",      baselineUs := 3100, candidateUs := 3050 },
  { gpuId := "m4_air",             baselineUs := 900,  candidateUs := 810  },
  { gpuId := "m4_pro",             baselineUs := 540,  candidateUs := 520  },
  { gpuId := "nvidia_a100",        baselineUs := 240,  candidateUs := 245  },
  { gpuId := "nvidia_l4",          baselineUs := 620,  candidateUs := 610  },
  { gpuId := "nvidia_rtx4060",     baselineUs := 500,  candidateUs := 510  },
  { gpuId := "nvidia_t4",          baselineUs := 1150, candidateUs := 1140 }
]

private def validAutoTuneCand : AutoTuneCandidate := {
  sceneId         := 12
  tyEnvList       := [.tyF32, .tyF32, .tyF32, .tyF32]
  beforeNode      := sampleFloatBefore
  afterNode       := sampleFloatAfter
  rewriteCert     := sampleCongCert
  fieldBox        := validFieldBox
  foldedLipScale? := none
  mdtSlotsUsed    := 12
  simTimeMs       := 6
  gpuCosts        := validGpuCosts9
}

/-- Positive Controls: valid `SCRATCH` netcode layout, full-module Tier A `tick_sim`, out-of-order
    2-peer speculative rollback convergence (with duplicate packet idempotence!), real CYK/BFS/WTZ3
    spell submission, and real 9-GPU + structurally linked `FieldCert` auto-tune candidate! -/
theorem witness_positive_netcode_spell_autotune :
    let p0t0 : PeerInput := { tick := 0, peerId := 0, actionWord := 0x11#32, authTag := 1#64 }
    let p1t0 : PeerInput := { tick := 0, peerId := 1, actionWord := 0x22#32, authTag := 2#64 }
    let p0t1 : PeerInput := { tick := 1, peerId := 0, actionWord := 0x33#32, authTag := 3#64 }
    let p1t1 : PeerInput := { tick := 1, peerId := 1, actionWord := 0x44#32, authTag := 4#64 }
    let schedA : List (Option PeerInput) := [some p0t0, some p1t0, none, some p0t1, some p1t1, none]
    let schedB : List (Option PeerInput) := [some p1t0, some p1t0, none, some p1t1, none, some p0t0, some p0t1]
    canonicalNetcodeMemCfg.valid = true ∧
    isTierATickSimModule canonicalTickSimWasm = true ∧
    checkTwoPeerConvergence 2 2 [1#32, 2#32, 3#32, 4#32] schedA schedB = true ∧
    checkWtz3SpellPolicy validSpellSub = true ∧
    checkAutoTuneCandidate validAutoTuneCand = true := by
  decide

/-- Mutant #20 (isolated!): `witness_reject_netcode_rollback_desync` —
    rejects equivocation, enforces exact duplicate-packet idempotence (zero `inputLog` growth /
    zero double-apply), rejects unauthenticated `authTag = 0`, rejects future-tick circular-ring
    overflow (`tick := 64`), rejects single-op non-Tier-A WASM mutations (`.f32Div`, `.call` to
    float callee, `.block (.val .f32)`), rejects `DECK_STATE` / below-`SCRATCH` / `> 16 KiB` /
    non-intra-tick `undo_ring` configs, rejects vacuous `targetTick = 0` / empty `initMem`, and
    enforces end-to-end 17-tick `D_max = 16` freeze! -/
theorem witness_reject_netcode_rollback_desync :
    let p0t0A : PeerInput := { tick := 0, peerId := 0, actionWord := 0x11#32, authTag := 1#64 }
    let p0t0B : PeerInput := { tick := 0, peerId := 0, actionWord := 0x99#32, authTag := 1#64 }
    let p1t0  : PeerInput := { tick := 0, peerId := 1, actionWord := 0x22#32, authTag := 2#64 }
    let pUnauth : PeerInput := { tick := 0, peerId := 0, actionWord := 0x11#32, authTag := 0#64 }
    let pFuture : PeerInput := { tick := 64, peerId := 0, actionWord := 0x11#32, authTag := 1#64 }
    let schedA : List (Option PeerInput) := [some p0t0A, some p1t0, none]
    let schedB : List (Option PeerInput) := [some p0t0B, some p1t0, none]
    -- Strictly isolated `checkStaticModuleV2`-VALID WASM mutations on `canonicalTickSimWasm`!
    let badFloatOpMod : WasmModule := { canonicalTickSimWasm with
      funcs := [{ typeIdx := 0, locals := [], body := [.f32Const 0#32, .f32Const 0#32, .f32Div, .drop, .localGet 0, .ret] }] }
    let badDivOpMod : WasmModule := { canonicalTickSimWasm with
      funcs := [{ typeIdx := 0, locals := [], body := [.localGet 0, .i32Const 1#32, .i32DivS, .ret] }] }
    let badCallCalleeMod : WasmModule := { canonicalTickSimWasm with
      funcs := [
        { typeIdx := 0, locals := [], body := [.localGet 0, .call 1, .ret] },
        { typeIdx := 0, locals := [], body := [.f32Const 0#32, .f32Abs, .drop, .localGet 0, .ret] }
      ] }
    let badBlockTyMod : WasmModule := { canonicalTickSimWasm with
      funcs := [{ typeIdx := 0, locals := [], body := [.block (.val .f32) [.localGet 0, .ret], .drop, .localGet 0, .ret] }] }
    let badLocalTyMod : WasmModule := { canonicalTickSimWasm with
      funcs := [{ typeIdx := 0, locals := [.f32], body := [.localGet 0, .ret] }] }
    let ticks17 : List (Option PeerInput) := List.replicate 17 none
    -- (a) Equivocation rejected across peers AND single peer + exact duplicate idempotence
    checkTwoPeerConvergence 2 1 [1#32, 2#32] schedA schedB = false ∧
    (match deliverPacket (initRollbackPeer 2 [1#32, 2#32]) p0t0A with
     | some st1 => (deliverPacket st1 p0t0B).isNone && (deliverPacket st1 p0t0A == some st1)
     | none => false) = true ∧
    -- (b) Unauthenticated `authTag = 0` and future-tick ring overflow (`tick = 64`) rejected
    (deliverPacket (initRollbackPeer 2 [1#32, 2#32]) pUnauth).isNone = true ∧
    (deliverPacket (initRollbackPeer 2 [1#32, 2#32]) pFuture).isNone = true ∧
    -- (c) Strictly isolated non-Tier-A WASM mutations PASS `checkStaticModuleV2` and FAIL `isTierATickSimModule`!
    (checkStaticModuleV2 badFloatOpMod = true ∧ isTierATickSimModule badFloatOpMod = false) ∧
    (checkStaticModuleV2 badDivOpMod = true ∧ isTierATickSimModule badDivOpMod = false) ∧
    (checkStaticModuleV2 badCallCalleeMod = true ∧ isTierATickSimModule badCallCalleeMod = false) ∧
    (checkStaticModuleV2 badBlockTyMod = true ∧ isTierATickSimModule badBlockTyMod = false) ∧
    (checkStaticModuleV2 badLocalTyMod = true ∧ isTierATickSimModule badLocalTyMod = false) ∧
    -- (d) Memory layout exploits rejected (`DECK_STATE`, `WTZ3` regfile `0x244000`, `deck_check` `0x245000`, `> 16 KiB`, non-intra-tick undo)
    ({ canonicalNetcodeMemCfg with inputRingBase := 0x000000 } : NetcodeMemoryConfig).valid = false ∧
    ({ canonicalNetcodeMemCfg with inputRingBase := 0x244000 } : NetcodeMemoryConfig).valid = false ∧
    ({ canonicalNetcodeMemCfg with inputRingBase := 0x245000 } : NetcodeMemoryConfig).valid = false ∧
    ({ canonicalNetcodeMemCfg with inputRingBytes := 16388 } : NetcodeMemoryConfig).valid = false ∧
    ({ canonicalNetcodeMemCfg with undoRingIntraTick := false } : NetcodeMemoryConfig).valid = false ∧
    -- (e) Vacuous convergence (`targetTick = 0` or empty `initMem`) and end-to-end 17-tick `D_max = 16` freeze rejected!
    checkTwoPeerConvergence 2 0 [1#32] [] [] = false ∧
    checkTwoPeerConvergence 2 1 [] schedA schedA = false ∧
    (runPeerSchedule 2 17 [1#32] ticks17).isNone = true := by
  decide

set_option maxRecDepth 2048 in
/-- Mutant #21 (isolated!): `witness_reject_spell_policy_violation` —
    single-field mutations on `validSpellSub` for real ambiguous CYK grammar (`2` parses), empty
    utterance, energy gain, zero energy, over-cap energy, uncounterable strike, over-cap `maxHops`,
    over-260-op tape, client signing key leak, runtime compile, `castTimeUs = 0`, and `castTimeUs = 500`! -/
theorem witness_reject_spell_policy_violation :
    let ambigLex : List CcgLexEntry := { tokenId := 1, cat := .matter } :: canonicalCcgLex
    let uncounterGraph : SpellCounterGraph := { canonicalCounterGraph with strikeIds := [10, 11, 99] }
    let w1 := [sampleWtz3Word]
    let w2 := w1 ++ w1
    let w4 := w2 ++ w2
    let w8 := w4 ++ w4
    let w16 := w8 ++ w8
    let w32 := w16 ++ w16
    let w64 := w32 ++ w32
    let w128 := w64 ++ w64
    let w261 := w128 ++ w128 ++ w4 ++ w1
    checkWtz3SpellPolicy { validSpellSub with ccgLex := ambigLex } = false ∧
    checkWtz3SpellPolicy { validSpellSub with utteranceTokens := [] } = false ∧
    checkWtz3SpellPolicy { validSpellSub with outputEnergyQ16 := 13 * 65536 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with outputEnergyQ16 := 0 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with inputEnergyQ16 := maxSpellEnergyQ16 + 1 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with counterGraph := uncounterGraph } = false ∧
    checkWtz3SpellPolicy { validSpellSub with counterGraph := { canonicalCounterGraph with maxHops := 9 } } = false ∧
    checkWtz3SpellPolicy { validSpellSub with wtz3Words := w261 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with clientSigningKeysCount := 1 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with runtimeCompilesCount := 1 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with castTimeUs := 0 } = false ∧
    checkWtz3SpellPolicy { validSpellSub with castTimeUs := 500 } = false := by
  decide

/-- Mutant #22 (isolated!): `witness_reject_autotune_unverified_rewrite` —
    single-field mutations on `validAutoTuneCand` for invalid RVSDG rewrite, `.refl` no-op rewrite,
    unsafe `afterNode` failing structurally linked `checkFieldCert` (Lipschitz `2.0` without scale
    folding), `+6%` regression on `"nvidia_rtx4060"`, fake GPU substitution omitting real profile,
    duplicate GPU ID, `simTimeMs = 0`, `simTimeMs = 10`, `mdtSlotsUsed = 31`, `baselineUs = 0`,
    and non-Pareto `+5%` regression on `amd_rdna2_handheld`! -/
theorem witness_reject_autotune_unverified_rewrite :
    -- Valid full-box Tier C rewrite `((x + x) + (0 + 0)) -> (x + x) + 0` where ONLY `checkFieldCert` kills `L = 2.0`!
    let unsafeBefore : RvsdgNode :=
      .simple (.prim .addF32) [
        .simple (.prim .addF32) [.simple (.param 0) [], .simple (.param 0) []],
        .simple (.prim .addF32) [.simple (.litF12 0#13) [], .simple (.litF12 0#13) []]
      ]
    let unsafeAfter : RvsdgNode :=
      .simple (.prim .addF32) [
        .simple (.prim .addF32) [.simple (.param 0) [], .simple (.param 0) []],
        .simple (.litF12 0#13) []
      ]
    -- Empty-domainBox scene-deletion exploit `norm3(x,y,z) -> 0`
    let emptyBoxSceneDelCert : TierCFloatRewriteCert := {
      domainBox := [], lhsInterval := { lo := 0, hi := 0, finite := true },
      rhsInterval := { lo := 0, hi := 0, finite := true }, maxErrMicro := 1
    }
    -- Huge-maxErrMicro scene-deletion exploit `x -> 0` over full box
    let hugeErrCert : TierCFloatRewriteCert := {
      domainBox := fullBoxIntervals4,
      lhsInterval := { lo := -1000000, hi := 1000000, finite := true },
      rhsInterval := { lo := 0, hi := 0, finite := true },
      maxErrMicro := 1000000
    }
    -- Integer-to-float `.tierA` type confusion exploit
    let i64Before : RvsdgNode :=
      .simple (.prim .addI64) [.simple (.param 0) [], .simple (.litI64 0) []]
    -- `.congSimple (.prim .mulF32)` multiplicative error amplification (`8192 * 0.976mm = 7.995m`!)
    let mulAmpBefore : RvsdgNode :=
      .simple (.prim .mulF32) [.simple (.litF12 0x0700#13) [], .simple (.litF12 0x0140#13) []]
    let mulAmpAfter : RvsdgNode :=
      .simple (.prim .mulF32) [.simple (.litF12 0x0700#13) [], .simple (.litF12 0x0000#13) []]
    let mulAmpCert : RvsdgRewriteCert :=
      .congSimple (.prim .mulF32) [.tierA .refl, .tierC {
        domainBox := fullBoxIntervals4, lhsInterval := { lo := 976, hi := 976, finite := true },
        rhsInterval := { lo := 0, hi := 0, finite := true }, maxErrMicro := 976
      }]
    -- `.trans` additive error drift (`1.953mm > 1mm` across two `<= 1mm` leaves!)
    let transDriftBefore : RvsdgNode := .simple (.litF12 0x0180#13) []
    let transDriftMid    : RvsdgNode := .simple (.litF12 0x0140#13) []
    let transDriftAfter  : RvsdgNode := .simple (.litF12 0x0000#13) []
    let transDriftCert : RvsdgRewriteCert :=
      .trans transDriftMid
        (.tierC { domainBox := fullBoxIntervals4, lhsInterval := { lo := 1953, hi := 1953, finite := true },
                  rhsInterval := { lo := 976, hi := 976, finite := true }, maxErrMicro := 977 })
        (.tierC { domainBox := fullBoxIntervals4, lhsInterval := { lo := 976, hi := 976, finite := true },
                  rhsInterval := { lo := 0, hi := 0, finite := true }, maxErrMicro := 976 })
    -- `sminF32` `kImm != 0x0380#13` NaN bypass exploit
    let sminBadKBefore : RvsdgNode :=
      .simple (.prim .sminF32) [
        .simple (.prim .addF32) [.simple (.litF12 0x02A6#13) [], .simple (.litF12 0#13) []],
        .simple (.litF12 0x02A6#13) [], .simple (.litF12 0#13) []
      ]
    let sminBadKAfter : RvsdgNode :=
      .simple (.prim .sminF32) [.simple (.litF12 0x02A6#13) [], .simple (.litF12 0x02A6#13) [], .simple (.litF12 0#13) []]
    let sminBadKCert : RvsdgRewriteCert :=
      .congSimple (.prim .sminF32) [
        .tierC { domainBox := fullBoxIntervals4, lhsInterval := { lo := 49804, hi := 49804, finite := true },
                 rhsInterval := { lo := 49804, hi := 49804, finite := true }, maxErrMicro := 1 },
        .tierA .refl, .tierA .refl
      ]
    -- Out-of-domain `param 4` deletion exploit
    let param4Cert : RvsdgRewriteCert :=
      .tierC { domainBox := fullBoxIntervals4, lhsInterval := { lo := 0, hi := 0, finite := true },
               rhsInterval := { lo := 0, hi := 0, finite := true }, maxErrMicro := 1 }
    let regressedGpus : List GpuCostPair :=
      validGpuCosts9.map (fun g => if g.gpuId == "nvidia_rtx4060" then { g with candidateUs := 530 } else g)
    let fakeSubGpus : List GpuCostPair :=
      validGpuCosts9.map (fun g => if g.gpuId == "nvidia_t4" then { g with gpuId := "fake_gpu" } else g)
    let extra10thGpus : List GpuCostPair :=
      { gpuId := "extra_bogus_gpu", baselineUs := 100, candidateUs := 100 } :: validGpuCosts9
    let dupGpus : List GpuCostPair :=
      { gpuId := "m4_air", baselineUs := 900, candidateUs := 810 } :: validGpuCosts9
    let zeroBaseGpus : List GpuCostPair :=
      validGpuCosts9.map (fun g => if g.gpuId == "nvidia_t4" then { g with baselineUs := 0 } else g)
    let nonParetoGpus : List GpuCostPair :=
      validGpuCosts9.map (fun g => if g.gpuId == "amd_rdna2_handheld" then { g with candidateUs := 4300 } else g)
    let zeroVolBox : DomainBox4 := { validFieldBox with xLo := 0, xHi := 0 }
    checkAutoTuneCandidate { validAutoTuneCand with afterNode := .simple (.litF12 1#13) [] } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with beforeNode := sampleFloatAfter, rewriteCert := .tierA .refl } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with beforeNode := unsafeBefore, afterNode := unsafeAfter, rewriteCert := sampleCongCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := .simple (.prim .norm3F32) [.simple (.param 0) [], .simple (.param 1) [], .simple (.param 2) []],
      afterNode := .simple (.litF12 0#13) [], rewriteCert := .tierC emptyBoxSceneDelCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := .simple (.param 0) [], afterNode := .simple (.litF12 0#13) [],
      rewriteCert := .tierC hugeErrCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      tyEnvList := [.tyI64], beforeNode := i64Before, afterNode := .simple (.param 0) [],
      rewriteCert := .tierA .addZeroI64 } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := mulAmpBefore, afterNode := mulAmpAfter, rewriteCert := mulAmpCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := transDriftBefore, afterNode := transDriftAfter, rewriteCert := transDriftCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := sminBadKBefore, afterNode := sminBadKAfter, rewriteCert := sminBadKCert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with
      beforeNode := .simple (.param 4) [], afterNode := .simple (.litF12 0#13) [],
      rewriteCert := param4Cert } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with fieldBox := zeroVolBox } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := regressedGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := fakeSubGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := extra10thGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := dupGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := zeroBaseGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with gpuCosts := nonParetoGpus } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with mdtSlotsUsed := 31 } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with simTimeMs := 0 } = false ∧
    checkAutoTuneCandidate { validAutoTuneCand with simTimeMs := 10 } = false := by
  decide

end Wrela.Spec.Epoch3.Netcode
