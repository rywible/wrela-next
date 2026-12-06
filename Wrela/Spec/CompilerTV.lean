/-
Pure-Kernel Dual RVSDG Compiler, Deterministic PGO, and Context-Keyed Digest-Cached
Translation Validation Specification (`Wrela.Spec.CompilerTV`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Models:
- Dual RVSDG operational semantics:
  - `FluxExpr` with explicit `AccuracyClass` (`exact` vs `fast`): under `.exact`,
    `fma(a, b, c)` has distinct single-rounding semantics (`fmaQ4`) from unfused
    `add(mul(a, b), c)` (`mulQ4`), making `@exact` FMA contraction provably UNSOUND
    (both left and right operands) and strictly rejected by rules and Translation Validation.
  - `PhaseExpr` with 32-bit wrapping arithmetic, trap-free `DIV`/`REM`, structured `gamma`/`theta`.
- Verified E-Graph rewrite table (`RewriteRule`, closed enum, `0` wildcards) including
  `AccuracyClass`-guarded FMA fusion and `ValueFact`-guarded branch folding (`fluxSelectPosFromFact`).
- Multi-step trace-witnessed Translation Validation (`tvTraceEquiv`) + context-keyed digest cache
  (`tvCacheHit` / `tvCheckCached`) keyed by ALL 4 plan-mandated dimensions (`valueFacts`,
  `accuracy`, `mdtHash`, `regionMasks`), preserving `CacheValid` (soundness + digest integrity)
  across every cache update (preventing cache-poisoning exploits).
- Deterministic Proof-Guided Optimization (`PgoBudget := { maxSteps, maxConflicts }`, zero
  wall-clock timeouts) honoring BOTH `maxSteps` and `maxConflicts`, returning `(optExpr, trace)`.
- Non-bypassable `VerifiedCompilerTV` binding `impl` directly to `FluxIR` PGO, `PhaseIR`
  bottom-up optimization, trace-verified TV, `CacheValid` preservation, `Genesis.ExactBitDet`,
  `Genesis.WcetHalts`, and lossless 64-bit `GenesisObs`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.CompilerTV

open Wrela.Spec.Genesis

/-- Floating-point / algebraic accuracy class for RVSDG regions. -/
inductive AccuracyClass where
  | exact -- `@exact`: bit-exact, zero FMA contraction or reassociation
  | fast  -- `@fast`: permits bounded FMA contraction under `FtzRel`
  deriving DecidableEq

def AccuracyClass.code : AccuracyClass → UInt8
  | .exact => 0
  | .fast  => 1

/-- Closed `FluxIR` RVSDG expression tree (explicit `letShare` DAG node). -/
inductive FluxExpr where
  | const    (v : Int)
  | var      (idx : Nat)
  | add      (a b : FluxExpr)
  | sub      (a b : FluxExpr)
  | mul      (a b : FluxExpr)
  | fma      (a b c : FluxExpr)
  | neg      (a : FluxExpr)
  | min      (a b : FluxExpr)
  | max      (a b : FluxExpr)
  | select   (cond t f : FluxExpr)
  | letShare (bound body : FluxExpr)
  deriving DecidableEq

/-- Closed `PhaseIR` RVSDG 32-bit integer/control expression tree (structured `gamma`/`theta`). -/
inductive PhaseExpr where
  | const32  (v : BitVec 32)
  | var32    (idx : Nat)
  | add32    (a b : PhaseExpr)
  | sub32    (a b : PhaseExpr)
  | mul32    (a b : PhaseExpr)
  | divS32   (a b : PhaseExpr)
  | remS32   (a b : PhaseExpr)
  | and32    (a b : PhaseExpr)
  | or32     (a b : PhaseExpr)
  | xor32    (a b : PhaseExpr)
  | eq32     (a b : PhaseExpr)
  | ltS32    (a b : PhaseExpr)
  | gamma    (cond t f : PhaseExpr)
  | theta    (init : PhaseExpr) (stepDelta : BitVec 32) (trips : Nat)
  deriving DecidableEq

/-- Fixed-point Q4 (`1/16`) rounded multiplication vs single-rounded FMA:
    On `(5, 5, -2)`: unfused `mulQ4 5 5 + (-2) = tdiv 25 16 - 2 = 1 - 2 = -1`,
    while fused `fmaQ4 5 5 (-2) = tdiv (25 - 32) 16 = 0` (`-1 ≠ 0`), faithfully
    capturing IEEE-754 double-rounding vs single-rounding FMA divergence under `@exact`. -/
def mulQ4 (a b : Int) : Int :=
  Int.tdiv (a * b) 16

def fmaQ4 (a b c : Int) : Int :=
  Int.tdiv (a * b + c * 16) 16

/-- Operational semantics of `FluxExpr` parameterized by `AccuracyClass`.
    Under `.exact`, `mul` and `fma` have distinct double-vs-single-rounding semantics (`mulQ4` vs `fmaQ4`).
    Under `.fast`, `mul` and `fma` share algebraic `va * vb` / `va * vb + vc` semantics. -/
def evalFlux (acc : AccuracyClass) (env : List Int) : FluxExpr → Int
  | .const v => v
  | .var i => env.getD i 0
  | .add a b => evalFlux acc env a + evalFlux acc env b
  | .sub a b => evalFlux acc env a - evalFlux acc env b
  | .mul a b =>
    let va := evalFlux acc env a
    let vb := evalFlux acc env b
    match acc with
    | .exact => mulQ4 va vb
    | .fast  => va * vb
  | .fma a b c =>
    let va := evalFlux acc env a
    let vb := evalFlux acc env b
    let vc := evalFlux acc env c
    match acc with
    | .exact => fmaQ4 va vb vc
    | .fast  => va * vb + vc
  | .neg a => -(evalFlux acc env a)
  | .min a b =>
    let va := evalFlux acc env a
    let vb := evalFlux acc env b
    if va <= vb then va else vb
  | .max a b =>
    let va := evalFlux acc env a
    let vb := evalFlux acc env b
    if va >= vb then va else vb
  | .select c t f =>
    if evalFlux acc env c != 0 then evalFlux acc env t else evalFlux acc env f
  | .letShare bound body =>
    let v := evalFlux acc env bound
    evalFlux acc (v :: env) body

/-- Trap-free signed 32-bit division matching `PhaseIsa` (`div0 = 0`, `INT_MIN / -1 = INT_MIN`). -/
def trapFreeDivS32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 then 0#32
  else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then 0x80000000#32
  else BitVec.sdiv a b

/-- Trap-free signed 32-bit remainder matching `PhaseIsa` (`rem0 = 0`, `INT_MIN % -1 = 0`). -/
def trapFreeRemS32 (a b : BitVec 32) : BitVec 32 :=
  if b == 0#32 then 0#32
  else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then 0#32
  else BitVec.srem a b

/-- `O(1)` closed-form `theta` loop evaluator (`init + trips * delta` mod `2^32`). -/
def evalThetaClosed (init : BitVec 32) (delta : BitVec 32) (trips : Nat) : BitVec 32 :=
  init + BitVec.ofNat 32 trips * delta

/-- Operational semantics of `PhaseExpr`. -/
def evalPhase (env : List (BitVec 32)) : PhaseExpr → BitVec 32
  | .const32 v => v
  | .var32 i => env.getD i 0#32
  | .add32 a b => evalPhase env a + evalPhase env b
  | .sub32 a b => evalPhase env a - evalPhase env b
  | .mul32 a b => evalPhase env a * evalPhase env b
  | .divS32 a b => trapFreeDivS32 (evalPhase env a) (evalPhase env b)
  | .remS32 a b => trapFreeRemS32 (evalPhase env a) (evalPhase env b)
  | .and32 a b => evalPhase env a &&& evalPhase env b
  | .or32 a b => evalPhase env a ||| evalPhase env b
  | .xor32 a b => evalPhase env a ^^^ evalPhase env b
  | .eq32 a b => if evalPhase env a == evalPhase env b then 1#32 else 0#32
  | .ltS32 a b => if BitVec.slt (evalPhase env a) (evalPhase env b) then 1#32 else 0#32
  | .gamma c t f => if evalPhase env c != 0#32 then evalPhase env t else evalPhase env f
  | .theta init delta trips => evalThetaClosed (evalPhase env init) delta trips

/-- Full Translation Validation context: ALL 4 plan-mandated dimensions.
    Changing ANY field invalidates cached TV verdicts! -/
structure ValueFact where
  varIdx : Nat
  lo     : Int
  hi     : Int
  deriving DecidableEq

structure TvContext where
  valueFacts  : List ValueFact
  accuracy    : AccuracyClass
  mdtHash     : UInt64
  regionMasks : UInt32
  deriving DecidableEq

/-- Predicate checking that runtime environment `env` satisfies all `ValueFact` intervals. -/
def envSatisfiesFacts (facts : List ValueFact) (env : List Int) : Prop :=
  ∀ vf ∈ facts, vf.lo ≤ env.getD vf.varIdx 0 ∧ env.getD vf.varIdx 0 ≤ vf.hi

/-- Checks whether `facts` statically guarantees `env[i] > 0` (nonzero). -/
def factProvesPos (facts : List ValueFact) (idx : Nat) : Bool :=
  facts.any (fun vf => vf.varIdx == idx && vf.lo > 0)

/-- Closed enum of verified E-Graph rewrite rules for `FluxIR` and `PhaseIR`. -/
inductive RewriteRule where
  | fluxAddZeroRight
  | fluxAddZeroLeft
  | fluxSubZeroRight
  | fluxSubSelf
  | fluxNegNeg
  | fluxMinSelf
  | fluxMaxSelf
  | fluxSelectPosFromFact
  | fluxFuseFmaFastOnly
  | phaseAddZeroRight
  | phaseSubSelf
  | phaseXorSelf
  | phaseAndIdem
  | phaseOrIdem
  | phaseThetaFold
  deriving DecidableEq

def allRewriteRules : List RewriteRule := [
  .fluxAddZeroRight, .fluxAddZeroLeft, .fluxSubZeroRight, .fluxSubSelf,
  .fluxNegNeg, .fluxMinSelf, .fluxMaxSelf, .fluxSelectPosFromFact, .fluxFuseFmaFastOnly,
  .phaseAddZeroRight, .phaseSubSelf, .phaseXorSelf, .phaseAndIdem,
  .phaseOrIdem, .phaseThetaFold
]

def RewriteRule.requiresFast : RewriteRule → Bool
  | .fluxAddZeroRight      => false
  | .fluxAddZeroLeft       => false
  | .fluxSubZeroRight      => false
  | .fluxSubSelf           => false
  | .fluxNegNeg            => false
  | .fluxMinSelf           => false
  | .fluxMaxSelf           => false
  | .fluxSelectPosFromFact => false
  | .fluxFuseFmaFastOnly   => true
  | .phaseAddZeroRight     => false
  | .phaseSubSelf          => false
  | .phaseXorSelf          => false
  | .phaseAndIdem          => false
  | .phaseOrIdem           => false
  | .phaseThetaFold        => false

def RewriteRule.allowedUnder (r : RewriteRule) (acc : AccuracyClass) : Bool :=
  if r.requiresFast then acc == .fast else true

/-- Applies a single `FluxIR` rewrite rule at the root of `e` (respecting `ctx.accuracy` and `ctx.valueFacts`). -/
def applyFluxRule (ctx : TvContext) (r : RewriteRule) (e : FluxExpr) : Option FluxExpr :=
  if !r.allowedUnder ctx.accuracy then none
  else
    match r with
    | .fluxAddZeroRight =>
      match e with
      | .add x (.const 0) => some x
      | _ => none
    | .fluxAddZeroLeft =>
      match e with
      | .add (.const 0) x => some x
      | _ => none
    | .fluxSubZeroRight =>
      match e with
      | .sub x (.const 0) => some x
      | _ => none
    | .fluxSubSelf =>
      match e with
      | .sub x y => if x == y then some (.const 0) else none
      | _ => none
    | .fluxNegNeg =>
      match e with
      | .neg (.neg x) => some x
      | _ => none
    | .fluxMinSelf =>
      match e with
      | .min x y => if x == y then some x else none
      | _ => none
    | .fluxMaxSelf =>
      match e with
      | .max x y => if x == y then some x else none
      | _ => none
    | .fluxSelectPosFromFact =>
      match e with
      | .select (.var i) t _ => if factProvesPos ctx.valueFacts i then some t else none
      | _ => none
    | .fluxFuseFmaFastOnly =>
      match e with
      | .add (.mul a b) c => some (.fma a b c)
      | .add c (.mul a b) => some (.fma a b c)
      | _ => none
    | .phaseAddZeroRight => none
    | .phaseSubSelf => none
    | .phaseXorSelf => none
    | .phaseAndIdem => none
    | .phaseOrIdem => none
    | .phaseThetaFold => none

/-- Applies a single `PhaseIR` rewrite rule at the root of `e`. -/
def applyPhaseRule (r : RewriteRule) (e : PhaseExpr) : Option PhaseExpr :=
  match r with
  | .phaseAddZeroRight =>
    match e with
    | .add32 x (.const32 0#32) => some x
    | _ => none
  | .phaseSubSelf =>
    match e with
    | .sub32 x y => if x == y then some (.const32 0#32) else none
    | _ => none
  | .phaseXorSelf =>
    match e with
    | .xor32 x y => if x == y then some (.const32 0#32) else none
    | _ => none
  | .phaseAndIdem =>
    match e with
    | .and32 x y => if x == y then some x else none
    | _ => none
  | .phaseOrIdem =>
    match e with
    | .or32 x y => if x == y then some x else none
    | _ => none
  | .phaseThetaFold =>
    match e with
    | .theta (.const32 v) d n => some (.const32 (evalThetaClosed v d n))
    | _ => none
  | .fluxAddZeroRight => none
  | .fluxAddZeroLeft => none
  | .fluxSubZeroRight => none
  | .fluxSubSelf => none
  | .fluxNegNeg => none
  | .fluxMinSelf => none
  | .fluxMaxSelf => none
  | .fluxSelectPosFromFact => none
  | .fluxFuseFmaFastOnly => none

/-- Deterministic FNV-1a 64-bit mixer with lossless sign-preserving `Int` encoding (no clamping!). -/
private def fnvMix64 (h : UInt64) (x : UInt64) : UInt64 :=
  (h ^^^ x) * 1099511628211

private def mixInt64 (h : UInt64) (v : Int) : UInt64 :=
  let signTag : UInt64 := if v < 0 then 0x5A5A5A5A5A5A5A5A else 0xA5A5A5A5A5A5A5A5
  let mag := v.natAbs
  let lo : UInt64 := mag.toUInt64
  let hi : UInt64 := (mag >>> 64).toUInt64
  fnvMix64 (fnvMix64 (fnvMix64 h signTag) lo) hi

def FluxExpr.digest : FluxExpr → UInt64
  | .const v => mixInt64 0x101 v
  | .var i => fnvMix64 0x102 i.toUInt64
  | .add a b => fnvMix64 (fnvMix64 0x103 a.digest) b.digest
  | .sub a b => fnvMix64 (fnvMix64 0x104 a.digest) b.digest
  | .mul a b => fnvMix64 (fnvMix64 0x105 a.digest) b.digest
  | .fma a b c => fnvMix64 (fnvMix64 (fnvMix64 0x106 a.digest) b.digest) c.digest
  | .neg a => fnvMix64 0x107 a.digest
  | .min a b => fnvMix64 (fnvMix64 0x108 a.digest) b.digest
  | .max a b => fnvMix64 (fnvMix64 0x109 a.digest) b.digest
  | .select c t f => fnvMix64 (fnvMix64 (fnvMix64 0x10A c.digest) t.digest) f.digest
  | .letShare b body => fnvMix64 (fnvMix64 0x10B b.digest) body.digest

def PhaseExpr.digest : PhaseExpr → UInt64
  | .const32 v => fnvMix64 0x201 v.toNat.toUInt64
  | .var32 i => fnvMix64 0x202 i.toUInt64
  | .add32 a b => fnvMix64 (fnvMix64 0x203 a.digest) b.digest
  | .sub32 a b => fnvMix64 (fnvMix64 0x204 a.digest) b.digest
  | .mul32 a b => fnvMix64 (fnvMix64 0x205 a.digest) b.digest
  | .divS32 a b => fnvMix64 (fnvMix64 0x206 a.digest) b.digest
  | .remS32 a b => fnvMix64 (fnvMix64 0x207 a.digest) b.digest
  | .and32 a b => fnvMix64 (fnvMix64 0x208 a.digest) b.digest
  | .or32 a b => fnvMix64 (fnvMix64 0x209 a.digest) b.digest
  | .xor32 a b => fnvMix64 (fnvMix64 0x20A a.digest) b.digest
  | .eq32 a b => fnvMix64 (fnvMix64 0x20B a.digest) b.digest
  | .ltS32 a b => fnvMix64 (fnvMix64 0x20C a.digest) b.digest
  | .gamma c t f => fnvMix64 (fnvMix64 (fnvMix64 0x20D c.digest) t.digest) f.digest
  | .theta init d n => fnvMix64 (fnvMix64 (fnvMix64 0x20E init.digest) d.toNat.toUInt64) n.toUInt64

def TvContext.digest (ctx : TvContext) : UInt64 :=
  let h0 := fnvMix64 14695981039346656037 ctx.accuracy.code.toUInt64
  let h1 := fnvMix64 h0 ctx.mdtHash
  let h2 := fnvMix64 h1 ctx.regionMasks.toUInt64
  ctx.valueFacts.foldl (fun acc vf =>
    mixInt64 (mixInt64 (fnvMix64 acc vf.varIdx.toUInt64) vf.lo) vf.hi) h2

/-- Context-keyed TV cache entry carrying both digests AND full `(src, dst, ctx)` structural key
    so hash collisions can NEVER cause an unsound cache hit. -/
structure TvCacheEntry where
  srcDigest : UInt64
  dstDigest : UInt64
  ctxDigest : UInt64
  src       : FluxExpr
  dst       : FluxExpr
  ctx       : TvContext
  deriving DecidableEq

/-- Cache soundness & digest integrity invariant (blocks cache-poisoning exploits!). -/
def CacheValid (cache : List TvCacheEntry) : Prop :=
  ∀ e ∈ cache,
    e.srcDigest = e.src.digest ∧
    e.dstDigest = e.dst.digest ∧
    e.ctxDigest = e.ctx.digest ∧
    (∀ env, envSatisfiesFacts e.ctx.valueFacts env →
      evalFlux e.ctx.accuracy env e.src = evalFlux e.ctx.accuracy env e.dst)

/-- Single-step structural Translation Validator (congruence-closed over sub-expressions).
    Note: inside `letShare`, variable indices shift by `+1` so `valueFacts` are cleared for body. -/
def tvStepEquiv (ctx : TvContext) (src dst : FluxExpr) : Bool :=
  if src == dst then true
  else
    let rootRuleOk := allRewriteRules.any (fun r => applyFluxRule ctx r src == some dst)
    if rootRuleOk then true
    else
      match src, dst with
      | .add a1 b1, .add a2 b2 => tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2
      | .sub a1 b1, .sub a2 b2 => tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2
      | .mul a1 b1, .mul a2 b2 => tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2
      | .fma a1 b1 c1, .fma a2 b2 c2 =>
        tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2 && tvStepEquiv ctx c1 c2
      | .neg a1, .neg a2 => tvStepEquiv ctx a1 a2
      | .min a1 b1, .min a2 b2 => tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2
      | .max a1 b1, .max a2 b2 => tvStepEquiv ctx a1 a2 && tvStepEquiv ctx b1 b2
      | .select c1 t1 f1, .select c2 t2 f2 =>
        tvStepEquiv ctx c1 c2 && tvStepEquiv ctx t1 t2 && tvStepEquiv ctx f1 f2
      | .letShare b1 body1, .letShare b2 body2 =>
        let bodyCtx : TvContext := { ctx with valueFacts := [] }
        tvStepEquiv ctx b1 b2 && tvStepEquiv bodyCtx body1 body2
      | _, _ => false

/-- Multi-step trace-witnessed Translation Validator: verifies `src -> e1 -> ... -> dst`
    step by step using `tvStepEquiv ctx`. -/
def tvTraceEquiv (ctx : TvContext) (cur dst : FluxExpr) : List FluxExpr → Bool
  | [] => tvStepEquiv ctx cur dst
  | mid :: rest => tvStepEquiv ctx cur mid && tvTraceEquiv ctx mid dst rest

/-- Pure context-keyed cache lookup predicate (requires exact match on ALL 4 `TvContext` fields!). -/
def tvCacheHit (cache : List TvCacheEntry) (ctx : TvContext) (src dst : FluxExpr) : Bool :=
  let sd := src.digest
  let dd := dst.digest
  let cd := ctx.digest
  cache.any (fun e =>
    e.srcDigest == sd && e.dstDigest == dd && e.ctxDigest == cd &&
    e.src == src && e.dst == dst && e.ctx == ctx)

/-- Cache-aware multi-step Translation Validation: checks context-keyed cache before running
    `tvTraceEquiv`, and inserts ONLY verified entries with exact digests. -/
def tvCheckCached (cache : List TvCacheEntry) (ctx : TvContext) (src dst : FluxExpr)
    (trace : List FluxExpr := []) : Bool × List TvCacheEntry :=
  if tvCacheHit cache ctx src dst then (true, cache)
  else if tvTraceEquiv ctx src dst trace then
    let entry : TvCacheEntry := {
      srcDigest := src.digest, dstDigest := dst.digest, ctxDigest := ctx.digest,
      src := src, dst := dst, ctx := ctx
    }
    (true, entry :: cache)
  else (false, cache)

/-- Strictly deterministic PGO budget (BOTH `maxSteps` and `maxConflicts` enforced; zero wall-clock!). -/
structure PgoBudget where
  maxSteps     : Nat
  maxConflicts : Nat
  deriving DecidableEq

/-- Deterministic Ring 2 PGO step state for `Genesis.WcetHalts` anchoring. -/
structure PgoExecState where
  expr          : FluxExpr
  trace         : List FluxExpr
  ctx           : TvContext
  remaining     : List RewriteRule
  stepsLeft     : Nat
  conflictsLeft : Nat
  deriving DecidableEq

/-- Applies the next allowed simplifying rewrite rule in deterministic list order,
    validating every candidate via `tvStepEquiv`, recording trace steps, and honoring
    BOTH `stepsLeft` and `conflictsLeft`. -/
def pgoStep (st : PgoExecState) : Option PgoExecState :=
  if st.stepsLeft == 0 || st.conflictsLeft == 0 then none
  else
    match st.remaining with
    | [] => none
    | r :: rs =>
      match applyFluxRule st.ctx r st.expr with
      | some e' =>
        if tvStepEquiv st.ctx st.expr e' then
          some {
            st with
              expr := e'
              trace := st.trace ++ [st.expr]
              remaining := rs
              stepsLeft := st.stepsLeft - 1
          }
        else
          some {
            st with
              remaining := rs
              stepsLeft := st.stepsLeft - 1
              conflictsLeft := st.conflictsLeft - 1
          }
      | none =>
        some {
          st with
            remaining := rs
            stepsLeft := st.stepsLeft - 1
            conflictsLeft := st.conflictsLeft - 1
        }

/-- Runs deterministic PGO optimization under `budget`, returning `(optExpr, trace)`. -/
def runPgoAux (st : PgoExecState) : Nat → FluxExpr × List FluxExpr
  | 0 => (st.expr, st.trace)
  | fuel + 1 =>
    match pgoStep st with
    | none => (st.expr, st.trace)
    | some st' => runPgoAux st' fuel

def runPgoWithTrace (budget : PgoBudget) (ctx : TvContext) (e : FluxExpr) : FluxExpr × List FluxExpr :=
  runPgoAux {
    expr := e, trace := [], ctx := ctx, remaining := allRewriteRules,
    stepsLeft := budget.maxSteps, conflictsLeft := budget.maxConflicts
  } (budget.maxSteps + 1)

/-- Observable projection covering full 64-bit `FluxExpr`, `PhaseExpr`, and `TvContext` digests. -/
def specObserveCompiler (ctx : TvContext) (fe : FluxExpr) (pe : PhaseExpr) : GenesisObs := {
  memImage := []
  outputWords := [
    BitVec.ofNat 32 (fe.digest &&& 0xFFFFFFFF).toNat,
    BitVec.ofNat 32 ((fe.digest >>> 32) &&& 0xFFFFFFFF).toNat,
    BitVec.ofNat 32 (pe.digest &&& 0xFFFFFFFF).toNat,
    BitVec.ofNat 32 ((pe.digest >>> 32) &&& 0xFFFFFFFF).toNat,
    BitVec.ofNat 32 (ctx.digest &&& 0xFFFFFFFF).toNat,
    BitVec.ofNat 32 ((ctx.digest >>> 32) &&& 0xFFFFFFFF).toNat
  ]
  simHash := 0#128
  stepsUsed := 1
  gpuBarrierUniform := true
  vramDisjoint := true
  enclosureValid := true
}

/-- Implementation interface bound directly to `Wrela.Impl.Ir.Compiler`. -/
structure CompilerTvImpl where
  optimizeFlux  : PgoBudget → TvContext → FluxExpr → FluxExpr × List FluxExpr
  optimizePhase : PhaseExpr → PhaseExpr
  verifyFlux    : List TvCacheEntry → TvContext → FluxExpr → FluxExpr → List FluxExpr → Bool × List TvCacheEntry
  applyPhase    : RewriteRule → PhaseExpr → Option PhaseExpr
  stepPgo       : PgoExecState → Option PgoExecState
  coveredRules  : List RewriteRule
  observe       : PgoBudget → TvContext → FluxExpr → PhaseExpr → GenesisObs

/-- Non-bypassable `VerifiedCompilerTV` anchored to `Genesis.ExactBitDet`, `Genesis.WcetHalts`,
    `GenesisObs`, `CacheValid` preservation, and concrete `FluxIR` + `PhaseIR` semantic soundness. -/
structure VerifiedCompilerTV (impl : CompilerTvImpl) : Prop where
  allRulesExact        : impl.coveredRules = allRewriteRules
  allRulesComplete     : ∀ r : RewriteRule, r ∈ impl.coveredRules
  optimizeFluxMatches  : ∀ b ctx src, impl.optimizeFlux b ctx src = runPgoWithTrace b ctx src
  verifyFluxMatches    : ∀ cache ctx src dst tr, impl.verifyFlux cache ctx src dst tr = tvCheckCached cache ctx src dst tr
  applyPhaseMatches    : ∀ r src, impl.applyPhase r src = applyPhaseRule r src
  stepPgoMatches       : ∀ st, impl.stepPgo st = pgoStep st
  phaseRuleSound       : ∀ r src dst env,
    impl.applyPhase r src = some dst → evalPhase env src = evalPhase env dst
  phaseOptPreservesSem : ∀ src env,
    evalPhase env (impl.optimizePhase src) = evalPhase env src
  phaseOptNonVacuous   : impl.optimizePhase (.xor32 (.var32 0) (.var32 0)) = .const32 0#32
  cachePreservesValid  : ∀ cache ctx src dst tr ok cache',
    CacheValid cache →
    impl.verifyFlux cache ctx src dst tr = (ok, cache') →
    CacheValid cache'
  cacheSound           : ∀ cache ctx src dst tr cache' env,
    CacheValid cache →
    envSatisfiesFacts ctx.valueFacts env →
    impl.verifyFlux cache ctx src dst tr = (true, cache') →
    evalFlux ctx.accuracy env src = evalFlux ctx.accuracy env dst
  pgoSelfValidates     : ∀ b ctx src,
    let (dst, tr) := impl.optimizeFlux b ctx src
    (impl.verifyFlux [] ctx src dst tr).1 = true
  pgoPreservesSem      : ∀ b ctx src env,
    envSatisfiesFacts ctx.valueFacts env →
    evalFlux ctx.accuracy env (impl.optimizeFlux b ctx src).1 = evalFlux ctx.accuracy env src
  pgoHalts             : ∀ (budget : PgoBudget) (ctx : TvContext) (src : FluxExpr),
    WcetHalts impl.stepPgo (budget.maxSteps + 1)
      { expr := src, trace := [], ctx := ctx, remaining := allRewriteRules,
        stepsLeft := budget.maxSteps, conflictsLeft := budget.maxConflicts }
  obsExact             : ∀ b ctx fe pe,
    impl.observe b ctx fe pe = specObserveCompiler ctx (impl.optimizeFlux b ctx fe).1 (impl.optimizePhase pe)
  obsDet               : ∀ b ctx, ExactBitDet
    (fun p : FluxExpr × PhaseExpr => (impl.observe b ctx p.1 p.2).outputWords)
    (fun p : FluxExpr × PhaseExpr => (specObserveCompiler ctx (impl.optimizeFlux b ctx p.1).1 (impl.optimizePhase p.2)).outputWords)

-- ---- Positive & Negative Witnesses ----

private def exactCtx : TvContext := {
  valueFacts := [{ varIdx := 0, lo := 1, hi := 100 }]
  accuracy := .exact
  mdtHash := 0x12345678
  regionMasks := 0x3
}

private def fastCtx : TvContext := {
  exactCtx with accuracy := .fast
}

theorem witness_accept_tv_exact_add_zero :
    tvStepEquiv exactCtx (.add (.var 0) (.const 0)) (.var 0) = true := by decide

theorem witness_accept_tv_fact_select_fold :
    tvStepEquiv exactCtx (.select (.var 0) (.const 7) (.const 9)) (.const 7) = true := by decide

theorem witness_accept_tv_fast_fma_fusion :
    tvStepEquiv fastCtx (.add (.mul (.var 0) (.var 1)) (.var 2)) (.fma (.var 0) (.var 1) (.var 2)) = true := by decide

theorem witness_accept_tv_multistep_pgo_and_tv :
    let b : PgoBudget := { maxSteps := 32, maxConflicts := 64 }
    let src : FluxExpr := .add (.const 0) (.sub (.var 0) (.const 0))
    let (dst, tr) := runPgoWithTrace b exactCtx src
    dst = .var 0 ∧ (tvCheckCached [] exactCtx src dst tr).1 = true := by decide

theorem witness_accept_tv_phase_div_trapfree :
    evalPhase [0x80000000#32, 0xFFFFFFFF#32] (.divS32 (.var32 0) (.var32 1)) = 0x80000000#32 ∧
    evalPhase [0x80000000#32, 0xFFFFFFFF#32] (.remS32 (.var32 0) (.var32 1)) = 0#32 ∧
    evalPhase [42#32, 0#32] (.divS32 (.var32 0) (.var32 1)) = 0#32 := by decide

theorem witness_accept_tv_cache_hit_same_ctx :
    let src : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
    let dst : FluxExpr := .fma (.var 0) (.var 1) (.var 2)
    let (ok1, cache1) := tvCheckCached [] fastCtx src dst []
    ok1 = true ∧ tvCacheHit cache1 fastCtx src dst = true := by decide

/-- Concrete counterexample proving BOTH left and right FMA contraction are UNSOUND under `@exact`! -/
theorem witness_reject_tv_unsound_exact_fma :
    let srcL : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
    let srcR : FluxExpr := .add (.var 2) (.mul (.var 0) (.var 1))
    let dst : FluxExpr := .fma (.var 0) (.var 1) (.var 2)
    tvStepEquiv exactCtx srcL dst = false ∧
    tvStepEquiv exactCtx srcR dst = false ∧
    evalFlux .exact [5, 5, -2] srcL ≠ evalFlux .exact [5, 5, -2] dst := by decide

/-- Isolated single-field cache invalidation: mutating strictly ONE field of `fastCtx` at a time
    (`accuracy`, `mdtHash`, `regionMasks`, or `valueFacts`) MUST miss `tvCacheHit`! -/
theorem witness_reject_tv_stale_cache_accuracy_change :
    let src : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
    let dst : FluxExpr := .fma (.var 0) (.var 1) (.var 2)
    let (_, fastCache) := tvCheckCached [] fastCtx src dst []
    tvCacheHit fastCache { fastCtx with accuracy := .exact } src dst = false ∧
    (tvCheckCached fastCache { fastCtx with accuracy := .exact } src dst []).1 = false := by decide

theorem witness_reject_tv_stale_cache_mdt_change :
    let src : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
    let dst : FluxExpr := .fma (.var 0) (.var 1) (.var 2)
    let (_, fastCache) := tvCheckCached [] fastCtx src dst []
    tvCacheHit fastCache { fastCtx with mdtHash := 0xDEADBEEF } src dst = false := by decide

theorem witness_reject_tv_stale_cache_region_mask_change :
    let src : FluxExpr := .add (.mul (.var 0) (.var 1)) (.var 2)
    let dst : FluxExpr := .fma (.var 0) (.var 1) (.var 2)
    let (_, fastCache) := tvCheckCached [] fastCtx src dst []
    tvCacheHit fastCache { fastCtx with regionMasks := 0xFF } src dst = false := by decide

theorem witness_reject_tv_stale_cache_value_facts_change :
    let src : FluxExpr := .select (.var 0) (.const 7) (.const 9)
    let dst : FluxExpr := .const 7
    let (_, posCache) := tvCheckCached [] exactCtx src dst []
    let unguardedCtx : TvContext := { exactCtx with valueFacts := [{ varIdx := 0, lo := -5, hi := 5 }] }
    tvCacheHit posCache unguardedCtx src dst = false ∧
    (tvCheckCached posCache unguardedCtx src dst []).1 = false := by decide

theorem witness_reject_tv_semantic_mismatch :
    tvStepEquiv fastCtx (.add (.var 0) (.const 1)) (.add (.var 0) (.const 2)) = false := by decide

theorem witness_reject_tv_zero_step_budget :
    let b : PgoBudget := { maxSteps := 0, maxConflicts := 64 }
    let e : FluxExpr := .add (.var 0) (.const 0)
    (runPgoWithTrace b exactCtx e).1 = e := by decide

theorem witness_reject_tv_zero_conflict_budget :
    let b : PgoBudget := { maxSteps := 64, maxConflicts := 0 }
    let e : FluxExpr := .add (.var 0) (.const 0)
    (runPgoWithTrace b exactCtx e).1 = e := by decide

theorem witness_reject_tv_neg_int_digest_collision :
    FluxExpr.digest (.const (-1000001)) ≠ FluxExpr.digest (.const (-2000000)) := by decide

theorem witness_reject_tv_noop_impl :
    let evilNoop : CompilerTvImpl := {
      optimizeFlux := fun _ _ e => (e, [])
      optimizePhase := fun e => e
      verifyFlux := fun c _ _ _ _ => (false, c)
      applyPhase := fun _ _ => none
      stepPgo := fun _ => none
      coveredRules := allRewriteRules
      observe := fun _ ctx fe pe => specObserveCompiler ctx fe pe
    }
    ¬ VerifiedCompilerTV evilNoop := by
  intro evilNoop h
  have hnv := h.phaseOptNonVacuous
  cases hnv

end Wrela.Spec.CompilerTV
