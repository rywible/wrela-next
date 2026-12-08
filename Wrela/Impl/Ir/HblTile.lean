/-
Epoch 2 Hierarchical Brick-Localized (HBL) Tile Compaction, Outward-Rounded Affine-Interval
Pruning, 4-Wide SLP Batching, & Ring 2 PGO MDT Compiler (`Wrela.Impl.Ir.HblTile`).

Zero `Lean.*` imports, zero `Mathlib.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`,
zero wildcards on closed enums.
- Builds compacted `8 B` `(wordOffset, wordLen)` `BrickTapeHeader` directories + `4 B` `FluxV2`
  per-brick sub-tapes so each `8×8` tile / spatial brick evaluates only its active primitives.
- Performs sound outward-rounded affine-interval pruning (`min`, `max`, `gamma`) emitting
  explicit `RewriteTvCert` certificates verified by `Wrela.Spec.Epoch2.CompilerTV`.
- Performs associative tree-height reduction and 4-wide SLP horizontal batching
  (`SUM4_H`, `MIN4_H`, `MAX4_H`) over exact associative ops (`i32Add`, `minOp`, `maxOp`).
- Exports production `runtimeCompilerTvV2Impl : CompilerTvV2Impl` directly proved by
  `Wrela.Proof.Epoch2.CompilerTV`.
-/

import Wrela.Spec.Genesis
import Wrela.Spec.Epoch2.ApproxConst
import Wrela.Spec.Epoch2.FluxV2Isa
import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Spec.Epoch2.CompilerTV

namespace Wrela.Impl.Ir.HblTile

open Wrela.Spec.Genesis
open Wrela.Spec.Epoch2.ApproxConst
open Wrela.Spec.Epoch2.FluxV2Isa
open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Spec.Epoch2.CompilerTV

/-- Compact `8 B` spatial brick directory entry referencing a compacted `FluxV2` sub-tape. -/
structure BrickTapeHeader where
  wordOffset : UInt32
  wordLen    : UInt32
  deriving DecidableEq, BEq

def encodeBrickHeader (h : BrickTapeHeader) : List UInt8 :=
  encU32LE h.wordOffset ++ encU32LE h.wordLen

/-- Builds a compacted flat `FluxV2` word buffer and `8 B`-per-brick `brickHdrBytes` directory
    from a list of per-brick pruned sub-tapes. Drops empty sub-tapes to uphold `0 < wordLen`. -/
def buildBrickDirectory (brickTapes : List (List (BitVec 32))) :
    List (BitVec 32) × List UInt8 × UInt32 :=
  let nonEmpty := brickTapes.filter (fun ws => !ws.isEmpty)
  let rec go (off : Nat) (accWords : List (BitVec 32)) (accHdrs : List UInt8) (cnt : Nat) :
      List (List (BitVec 32)) → List (BitVec 32) × List UInt8 × UInt32
    | [] => (accWords, accHdrs, UInt32.ofNat cnt)
    | ws :: rest =>
      let hdr : BrickTapeHeader := {
        wordOffset := UInt32.ofNat off
        wordLen := UInt32.ofNat ws.length
      }
      go (off + ws.length) (accWords ++ ws) (accHdrs ++ encodeBrickHeader hdr) (cnt + 1) rest
  go 0 [] [] 0 nonEmpty

-- ---- Outward-Rounded Per-Brick Affine-Interval Pruning ----

/-- Prunes a binary `min(a, b)` node on a brick when `a.hi + ε ≤ b.lo - ε` (or vice versa),
    returning `(keptLeft?, RewriteTvCert)` for Translation Validation. -/
def pruneBrickMin (ia ib : MicroInterval) (wgslErrMicro : Nat) : Bool × RewriteTvCert :=
  let canDropB := brickPruneMinSound ia ib wgslErrMicro
  (canDropB, {
    kind := .minOp
    ia := ia
    ib := ib
    wgslErrMicro := wgslErrMicro
    droppedB := canDropB
  })

/-- Prunes a binary `max(a, b)` node on a brick when `b.hi + ε ≤ a.lo - ε`,
    returning `(keptLeft?, RewriteTvCert)` for Translation Validation. -/
def pruneBrickMax (ia ib : MicroInterval) (wgslErrMicro : Nat) : Bool × RewriteTvCert :=
  let canDropB := brickPruneMaxSound ia ib wgslErrMicro
  (canDropB, {
    kind := .maxOp
    ia := ia
    ib := ib
    wgslErrMicro := wgslErrMicro
    droppedB := canDropB
  })

/-- Prunes a `GAMMA` condition branch on a brick when `ic` is strictly positive or strictly negative
    outside `±wgslErrMicro`, returning `(Option Bool, RewriteTvCert)` (`some true` = then, `some false` = else). -/
def pruneBrickGamma (ic : MicroInterval) (wgslErrMicro : Nat) : Option Bool × RewriteTvCert :=
  if brickPruneGammaTrueSound ic wgslErrMicro then
    (some true, {
      kind := .gammaTrue
      ia := ic
      ib := { lo := 0, hi := 0, finite := true }
      wgslErrMicro := wgslErrMicro
      droppedB := true
    })
  else if brickPruneGammaFalseSound ic wgslErrMicro then
    (some false, {
      kind := .gammaFalse
      ia := ic
      ib := { lo := 0, hi := 0, finite := true }
      wgslErrMicro := wgslErrMicro
      droppedB := true
    })
  else
    (none, {
      kind := .gammaTrue
      ia := ic
      ib := { lo := 0, hi := 0, finite := true }
      wgslErrMicro := wgslErrMicro
      droppedB := false
    })

-- ---- Associative Tree-Height Reduction & 4-Wide SLP Batching ----

/-- Builds a height-balanced binary tree from a non-empty list of leaves under `op`
    (depth `⌈log₂ n⌉`, cutting linear dependency chains by `4×` on 4-wide SLP packs). -/
private def buildBalancedAux (op : AssocReduceOp) : Nat → List ReduceTree → ReduceTree
  | _, [] => .lit 0
  | _, [t] => t
  | 0, t :: ts => ts.foldl (ReduceTree.node op) t
  | fuel + 1, ts =>
    let half := ts.length / 2
    let left := ts.take half
    let right := ts.drop half
    if left.isEmpty then buildBalancedAux op fuel right
    else if right.isEmpty then buildBalancedAux op fuel left
    else .node op (buildBalancedAux op fuel left) (buildBalancedAux op fuel right)

/-- Reduces tree height of any associative `ReduceTree` by flattening same-operator runs
    and rebuilding a balanced tree (passing `checkAssocTreeEq` identically!). -/
def balanceReduceTree : ReduceTree → ReduceTree
  | .lit v => .lit v
  | .var i => .var i
  | .node op l r =>
    let l' := balanceReduceTree l
    let r' := balanceReduceTree r
    let leaves := flattenAssoc op (.node op l' r')
    buildBalancedAux op leaves.length leaves

/-- Packs a 4-leaf linear chain `(((a ⊕ b) ⊕ c) ⊕ d)` into a balanced 4-wide SLP tree
    `((a ⊕ b) ⊕ (c ⊕ d))` matching `SUM4_H` / `MIN4_H` / `MAX4_H`. -/
def packSlp4 (op : AssocReduceOp) (a b c d : ReduceTree) : ReduceTree :=
  .node op (.node op a b) (.node op c d)

/-- Maps exact associative `AssocReduceOp` to its `FluxV2` 4-wide SLP horizontal reduction opcode. -/
def assocOpToSlpFluxV2Op : AssocReduceOp → FluxV2Op
  | .i32Add => .sum4H
  | .minOp  => .min4H
  | .maxOp  => .max4H

-- ---- Ring 2 PGO MDT Macro Table Builder ----

/-- Canonicalizes a candidate Ring 2 MDT macro body by stripping `.nop` padding and ordering
    commutative operands (`normalizeMdtStream`), producing a verified `MdtMacroEntry` if valid. -/
def buildVerifiedMdtEntry (slot : Nat) (pass : WgslPassTag) (rawCert : RawCert)
    (sourceBody : List (BitVec 32)) : Option MdtMacroEntry :=
  let fused := normalizeMdtStream sourceBody
  let entry : MdtMacroEntry := {
    slot := slot
    pass := pass
    rawCert := rawCert
    sourceBody := sourceBody
    body := fused
  }
  if entry.valid then some entry else none

-- ---- Production `CompilerTvV2Impl` Binding (Verified by `Wrela.Proof.Epoch2.CompilerTV`) ----

def observeCompilerTvV2 (tbl : List MdtMacroEntry) : GenesisObs := {
  memImage := []
  outputWords := []
  simHash := 0#128
  stepsUsed := tbl.length
  gpuBarrierUniform := true
  vramDisjoint := true
  enclosureValid := mdtTableValid tbl
}

/-- Production Epoch 2 `CompilerTvV2Impl` verified directly by `Wrela.Proof.Epoch2.CompilerTV`. -/
def runtimeCompilerTvV2Impl : CompilerTvV2Impl := {
  checkTreeEq  := checkAssocTreeEq
  checkRewrite := RewriteTvCert.valid
  checkMdt     := mdtTableValid
  evalMacro    := evalMdtStream
  observe      := observeCompilerTvV2
}

end Wrela.Impl.Ir.HblTile
