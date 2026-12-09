/-
Epoch 3 Proof-Producing E-Graph Optimizer over Dual RVSDG (`Wrela.Impl.Ir.EGraphOpt`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`,
zero wildcards on closed enums.
Runs fuel-capped deterministic equality saturation and rewrite extraction over `RvsdgNode`,
performing:
- Algebraic folding (`addZeroI64`, `mulOneI64`, `mulZeroI64`, `minIdemI64`, `maxIdemI64`, `notNotBool`)
- Constant branch & dead-branch folding (`gammaConstTrue`, `gammaConstFalse`, `gammaSameBranch`)
- Struct projection elimination (`structProjElim`)
- 4-wide SLP horizontal batching (`slp4SumPackI64`, `slp4MinPackI64`, `slp4MaxPackI64`)
- Certified Tier C float constant folding with outward-rounded `TierCFloatRewriteCert`
- Ring 2 MDT macro packing (`<= 30` slots via `HblTile.buildVerifiedMdtEntry`)
Every transformation emits an explicit `RvsdgRewriteCert` verified by `checkRvsdgRewriteCert`!
-/

import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CompilerTV
import Wrela.Spec.Epoch3.FluxDomain
import Wrela.Spec.Epoch3.RvsdgCompiler
import Wrela.Impl.Ir.HblTile

namespace Wrela.Impl.Ir.EGraphOpt

open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CompilerTV
open Wrela.Spec.Epoch3.FluxDomain
open Wrela.Spec.Epoch3.RvsdgCompiler
open Wrela.Impl.Ir.HblTile

/-- Output of proof-producing E-Graph optimization: optimized RVSDG node + verified certificate. -/
structure EGraphOptResult where
  before : RvsdgNode
  after  : RvsdgNode
  cert   : RvsdgRewriteCert
  rulesApplied : Nat

private def tryTierARule (tyEnv : Nat → FullCoreTy) (rule : TierARewriteRule)
    (before candidate : RvsdgNode) : Option (RvsdgNode × RvsdgRewriteCert) :=
  let cert := RvsdgRewriteCert.tierA rule
  if checkRvsdgRewriteCert tyEnv cert before candidate then
    some (candidate, cert)
  else none

/-- Attempts one single-step certified Tier A algebraic/SLP/structural or Tier C float
    simplification at the root over `domainBox`. -/
def simplifyRootOnce (tyEnv : Nat → FullCoreTy) (domainBox : List MicroInterval)
    (n : RvsdgNode) : Option (RvsdgNode × RvsdgRewriteCert) :=
  let boxEnv : Nat → MicroInterval := fun i => domainBox.getD i { lo := 0, hi := 0, finite := true }
  let tryTierC (candidate : RvsdgNode) : Option (RvsdgNode × RvsdgRewriteCert) :=
    let ivL := evalRvsdgInterval boxEnv n
    let ivR := evalRvsdgInterval boxEnv candidate
    let fc : TierCFloatRewriteCert := {
      domainBox := domainBox
      lhsInterval := ivL
      rhsInterval := ivR
      maxErrMicro := 1
    }
    if checkRvsdgRewriteCert tyEnv (.tierC fc) n candidate then some (candidate, .tierC fc) else none
  match n with
  | .gamma c t e =>
    match c with
    | .simple opC [] =>
      if opC == .litBool true then tryTierARule tyEnv .gammaConstTrue n t
      else if opC == .litBool false then tryTierARule tyEnv .gammaConstFalse n e
      else if t == e then tryTierARule tyEnv .gammaSameBranch n t
      else none
    | _ => none
  | .simple op args =>
    match op with
    | .proj idx =>
      match args with
      | [.simple opM fs] =>
        if opM == .mkStruct then
          match fs[idx]? with
          | some f => tryTierARule tyEnv .structProjElim n f
          | none => none
        else none
      | _ => none
    | .prim pop =>
      match pop with
      | .addI64 =>
        match args with
        | [a, .simple (.litI64 0) []] => tryTierARule tyEnv .addZeroI64 n a
        | [.simple (.litI64 0) [], a] => tryTierARule tyEnv .addZeroI64 n a
        | [.simple (.prim .addI64) [.simple (.prim .addI64) [a, b], c], d] =>
          tryTierARule tyEnv .slp4SumPackI64 n (.simple (.prim .slp4SumI64) [a, b, c, d])
        | _ => none
      | .mulI64 =>
        match args with
        | [a, .simple (.litI64 1) []] => tryTierARule tyEnv .mulOneI64 n a
        | [.simple (.litI64 1) [], a] => tryTierARule tyEnv .mulOneI64 n a
        | [.simple (.litI64 _) [], .simple (.litI64 0) []] =>
          tryTierARule tyEnv .mulZeroI64 n (.simple (.litI64 0) [])
        | [.simple (.litI64 0) [], .simple (.litI64 _) []] =>
          tryTierARule tyEnv .mulZeroI64 n (.simple (.litI64 0) [])
        | _ => none
      | .minI64 =>
        match args with
        | [a, b] =>
          if a == b then tryTierARule tyEnv .minIdemI64 n a
          else match a with
            | .simple (.prim .minI64) [.simple (.prim .minI64) [x, y], z] =>
              tryTierARule tyEnv .slp4MinPackI64 n (.simple (.prim .slp4MinI64) [x, y, z, b])
            | _ => none
        | _ => none
      | .maxI64 =>
        match args with
        | [a, b] =>
          if a == b then tryTierARule tyEnv .maxIdemI64 n a
          else match a with
            | .simple (.prim .maxI64) [.simple (.prim .maxI64) [x, y], z] =>
              tryTierARule tyEnv .slp4MaxPackI64 n (.simple (.prim .slp4MaxI64) [x, y, z, b])
            | _ => none
        | _ => none
      | .notBool =>
        match args with
        | [.simple (.prim .notBool) [a]] => tryTierARule tyEnv .notNotBool n a
        | _ => none
      | .addF32 =>
        -- Certified Tier C float identities `x + 0.0` / `0.0 + x` ONLY when interval check passes!
        match args with
        | [a, .simple (.litF12 0#13) []] => tryTierC a
        | [.simple (.litF12 0#13) [], a] => tryTierC a
        | _ => none
      | .subF32 =>
        match args with
        | [a, .simple (.litF12 0#13) []] => tryTierC a
        | _ => none
      | .mulF32 =>
        match args with
        | [a, .simple (.litF12 0x03C0#13) []] => tryTierC a
        | [.simple (.litF12 0x03C0#13) [], a] => tryTierC a
        | _ => none
      | .minF32 | .maxF32 =>
        match args with
        | [a, b] => if a == b then tryTierC a else none
        | _ => none
      | .subI64 | .addU32 | .subU32 | .mulU32
      | .absF32 | .sqrtF32 | .norm3F32 | .sminF32 | .polarWaveF32
      | .eqOp | .ltI64 | .leI64 | .andBool | .orBool
      | .slp4SumI64 | .slp4MinI64 | .slp4MaxI64 => none
    | .litI64 _ | .litU32 _ | .litF12 _ | .litBool _ | .litEnum _ | .param _
    | .mkStruct | .simLoad _ | .simStore _ | .outboxEmit _ | .letIn _ | .seq => none
  | .theta _ _ _ _ _ | .lambda _ _ _ _ => none

/-- Bottom-up proof-producing single pass over `RvsdgNode` returning `(n', cert, count)` guaranteed
    to satisfy `checkRvsdgRewriteCert tyEnv cert n n' = true` whenever `n` is well-typed & well-formed! -/
def optimizePass (tyEnv : Nat → FullCoreTy) (domainBox : List MicroInterval := []) :
    Nat → RvsdgNode → RvsdgNode × RvsdgRewriteCert × Nat
  | 0, n => (n, .tierA .refl, 0)
  | fuel + 1, n =>
    let (mid, c1, k1) :=
      match n with
      | .simple op args =>
        match op with
        | .letIn varIdx =>
          match args with
          | [rhs, body] =>
            let (rhs', cr, kr) := optimizePass tyEnv domainBox fuel rhs
            match inferRvsdgTy tyEnv rhs, inferRvsdgTy tyEnv rhs' with
            | some tr1, some tr2 =>
              if tr1 == tr2 then
                let tyEnv' := fun i => if i == varIdx then tr1 else tyEnv i
                let (body', cb, kb) := optimizePass tyEnv' domainBox fuel body
                let mNode := RvsdgNode.simple (.letIn varIdx) [rhs', body']
                let cert := RvsdgRewriteCert.congSimple (.letIn varIdx) [cr, cb]
                if checkRvsdgRewriteCert tyEnv cert n mNode then (mNode, cert, kr + kb)
                else (n, .tierA .refl, 0)
              else (n, .tierA .refl, 0)
            | _, _ => (n, .tierA .refl, 0)
          | _ => (n, .tierA .refl, 0)
        | .litI64 _ | .litU32 _ | .litF12 _ | .litBool _ | .litEnum _ | .param _
        | .prim _ | .mkStruct | .proj _ | .simLoad _ | .simStore _ | .outboxEmit _ | .seq =>
          let optArgs := args.map (optimizePass tyEnv domainBox fuel)
          let newArgs := optArgs.map (fun t => t.1)
          let certs := optArgs.map (fun t => t.2.1)
          let cnt := optArgs.foldl (fun a t => a + t.2.2) 0
          let mNode := RvsdgNode.simple op newArgs
          let cert := RvsdgRewriteCert.congSimple op certs
          if cnt > 0 && checkRvsdgRewriteCert tyEnv cert n mNode then (mNode, cert, cnt)
          else (n, .tierA .refl, 0)
      | .gamma c t e =>
        let (c', cc, kc) := optimizePass tyEnv domainBox fuel c
        let (t', ct, kt) := optimizePass tyEnv domainBox fuel t
        let (e', ce, ke) := optimizePass tyEnv domainBox fuel e
        let mNode := RvsdgNode.gamma c' t' e'
        let cert := RvsdgRewriteCert.congGamma cc ct ce
        if kc + kt + ke > 0 && checkRvsdgRewriteCert tyEnv cert n mNode then
          (mNode, cert, kc + kt + ke)
        else (n, .tierA .refl, 0)
      | .theta _ _ _ _ _ | .lambda _ _ _ _ => (n, .tierA .refl, 0)
    match simplifyRootOnce tyEnv domainBox mid with
    | none => (mid, c1, k1)
    | some (after, c2) =>
      if k1 == 0 then (after, c2, 1)
      else
        let combined := RvsdgRewriteCert.trans mid c1 c2
        if checkRvsdgRewriteCert tyEnv combined n after then (after, combined, k1 + 1)
        else (mid, c1, k1)

/-- Fuel-capped equality-saturation loop running up to `rounds` certified E-Graph passes
    over an explicit `domainBox` for Tier C float enclosures. -/
def optimizeRvsdgWithBox (tyEnv : Nat → FullCoreTy) (domainBox : List MicroInterval)
    (n : RvsdgNode) (rounds : Nat := 6) : EGraphOptResult :=
  let rec go (rem : Nat) (cur : RvsdgNode) (accCert : RvsdgRewriteCert) (accK : Nat) : EGraphOptResult :=
    match rem with
    | 0 => { before := n, after := cur, cert := accCert, rulesApplied := accK }
    | r + 1 =>
      let (nxt, cStep, kStep) := optimizePass tyEnv domainBox 16 cur
      if kStep == 0 || nxt == cur then
        { before := n, after := cur, cert := accCert, rulesApplied := accK }
      else
        let nextCert := if accK == 0 then cStep else .trans cur accCert cStep
        if checkRvsdgRewriteCert tyEnv nextCert n nxt then
          go r nxt nextCert (accK + kStep)
        else
          { before := n, after := cur, cert := accCert, rulesApplied := accK }
  go rounds n (.tierA .refl) 0

/-- Fuel-capped equality-saturation loop running up to `rounds` certified E-Graph passes. -/
def optimizeRvsdg (tyEnv : Nat → FullCoreTy) (n : RvsdgNode) (rounds : Nat := 6) : EGraphOptResult :=
  optimizeRvsdgWithBox tyEnv [] n rounds

/-- Unwraps top-level `.lambda`, runs certified E-Graph optimization directly inside the lambda
    body (`checkRvsdgRewriteCert tyEnv res.cert res.before res.after = true`), and re-wraps the
    optimized body in `.lambda`! -/
def optimizeLambdaOrNode (tyEnv : Nat → FullCoreTy) (n : RvsdgNode)
    (domainBox : List MicroInterval := []) (rounds : Nat := 6) : RvsdgNode × EGraphOptResult :=
  match n with
  | .lambda nm ps rt body =>
    let res := optimizeRvsdgWithBox tyEnv domainBox body rounds
    (.lambda nm ps rt res.after, res)
  | other =>
    let res := optimizeRvsdgWithBox tyEnv domainBox other rounds
    (res.after, res)

/-- Packs up to `30` hot 1..4-word sequences into a certified Ring 2 MDT macro table (`<= 480 B`)
    validated by `mdtTableValid`. -/
def packVerifiedMdtTable (pass : WgslPassTag) (rawCert : RawCert)
    (candidates : List (List (BitVec 32))) : List MdtMacroEntry :=
  let rec go (slot : Nat) (acc : List MdtMacroEntry) : List (List (BitVec 32)) → List MdtMacroEntry
    | [] => acc.reverse
    | body :: rest =>
      if slot ≥ maxRing2MdtSlots then acc.reverse
      else match buildVerifiedMdtEntry slot pass rawCert body with
        | some entry => go (slot + 1) (entry :: acc) rest
        | none => go slot acc rest
  let tbl := go 0 [] candidates
  if mdtTableValid tbl then tbl else []

end Wrela.Impl.Ir.EGraphOpt
