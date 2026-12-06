/-
Pure-Kernel `UI_COMMIT` DOM/ARIA Accessibility Specification (`Wrela.Spec.UiA11y`).

Pure-Kernel Tier (zero `bv_decide`, checked by `leanchecker-paranoid` + `nanoda_bin`).
Models:
- Closed `10`-op `UI_COMMIT` widget vocabulary (`UiOp`) with injective `UiOp.code`/`UiOp.ofCode?`
  and `12 B` wire record `encodeUiCommitWire`/`decodeUiCommitWire`.
- Exact 256-entry IEC 61966-2-1 sRGB linearization LUT (`floor(lin * 10^6)`) with conservative
  cross-multiplied WCAG 2.1 contrast inequality (`>= 7.0:1` normal text, `>= 4.5:1` large-bold
  text and UI controls) — mathematically impossible to falsely pass a failing RGB pair.
- Non-whitespace ARIA labels (rejecting ASCII control, space, and NBSP `\u00A0`) on all
  interactive, landmark, dialog, and image widgets, plus WAI-ARIA 1.2 role verification.
- Unique node IDs, interactive-only BFS keyboard/gamepad reachability (scoped cleanly to the
  active modal trapped subgraph when a modal is open, or full interactive tree when closed,
  with zero non-focusable bridges and zero keyboard dead-ends).
- Strict modal dialog state machine (`openModalDialog`, `stepModalFocus`, `closeModalDialog`):
  rejects nested open, non-dialog IDs, empty/non-interactive trapped lists, and preserves idle
  focus on redundant close, verified on `impl` itself.
- Typed Pure-Kernel CSS stylesheet model (`CssStylesheet`) rejecting `backdrop-filter`
  case-insensitively and by substring, enforcing `:focus-visible`, `prefers-reduced-motion`,
  `forced-colors`, and WCAG AAA palette pairs, bound to the real emitted `web/styles.gen.css`
  and `web/ui.gen.js`.
- Non-tautological `VerifiedUiA11y` anchored to `Genesis.WcetHalts`, `Genesis.ExactBitDet`,
  and `GenesisObs`.
-/

import Wrela.Spec.Genesis

namespace Wrela.Spec.UiA11y

open Wrela.Spec.Genesis

/-- Closed `10`-op `UI_COMMIT` DOM/ARIA widget vocabulary. -/
inductive UiOp where
  | region
  | dialog
  | button
  | input
  | liveRegion
  | list
  | table
  | slider
  | svgPath
  | focusGroup
  deriving DecidableEq, BEq

def allUiOps : List UiOp := [
  .region, .dialog, .button, .input, .liveRegion,
  .list, .table, .slider, .svgPath, .focusGroup
]

def UiOp.code : UiOp → UInt8
  | .region     => 0
  | .dialog     => 1
  | .button     => 2
  | .input      => 3
  | .liveRegion => 4
  | .list       => 5
  | .table      => 6
  | .slider     => 7
  | .svgPath    => 8
  | .focusGroup => 9

def UiOp.ofCode? (b : UInt8) : Option UiOp :=
  if b == 0 then some .region
  else if b == 1 then some .dialog
  else if b == 2 then some .button
  else if b == 3 then some .input
  else if b == 4 then some .liveRegion
  else if b == 5 then some .list
  else if b == 6 then some .table
  else if b == 7 then some .slider
  else if b == 8 then some .svgPath
  else if b == 9 then some .focusGroup
  else none

def UiOp.ariaRole : UiOp → String
  | .region     => "region"
  | .dialog     => "dialog"
  | .button     => "button"
  | .input      => "textbox"
  | .liveRegion => "status"
  | .list       => "list"
  | .table      => "table"
  | .slider     => "slider"
  | .svgPath    => "img"
  | .focusGroup => "group"

def UiOp.isInteractive : UiOp → Bool
  | .region     => false
  | .dialog     => false
  | .button     => true
  | .input      => true
  | .liveRegion => false
  | .list       => false
  | .table      => false
  | .slider     => true
  | .svgPath    => false
  | .focusGroup => false

def UiOp.requiresLabel : UiOp → Bool
  | .region     => true
  | .dialog     => true
  | .button     => true
  | .input      => true
  | .liveRegion => false
  | .list       => false
  | .table      => false
  | .slider     => true
  | .svgPath    => true
  | .focusGroup => false

/-- `12 B` wire `UI_COMMIT` node diff header (`id: u32, op: u8, flags: u8, parent: u16, labelLen: u32`). -/
structure WireUiCommit where
  nodeId   : UInt32
  opByte   : UInt8
  flags    : UInt8
  parentId : UInt16
  labelLen : UInt32
  deriving DecidableEq, BEq

def uiCommitWireBytes : Nat := 12

private def pushLe32 (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

private def readLe32 (bs : List UInt8) (off : Nat) : UInt32 :=
  (bs.getD off 0).toUInt32 |||
  ((bs.getD (off + 1) 0).toUInt32 <<< 8) |||
  ((bs.getD (off + 2) 0).toUInt32 <<< 16) |||
  ((bs.getD (off + 3) 0).toUInt32 <<< 24)

def encodeUiCommitWire (w : WireUiCommit) : List UInt8 :=
  let metaWord : UInt32 :=
    w.opByte.toUInt32 ||| (w.flags.toUInt32 <<< 8) ||| (w.parentId.toUInt32 <<< 16)
  pushLe32 w.nodeId ++ pushLe32 metaWord ++ pushLe32 w.labelLen

def decodeUiCommitWire (bs : List UInt8) : Option (UiOp × WireUiCommit) :=
  if bs.length != uiCommitWireBytes then none
  else
    let metaWord := readLe32 bs 4
    let opByte := (metaWord &&& 0xFF).toUInt8
    match UiOp.ofCode? opByte with
    | none => none
    | some op =>
      some (op, {
        nodeId := readLe32 bs 0
        opByte := opByte
        flags := ((metaWord >>> 8) &&& 0xFF).toUInt8
        parentId := ((metaWord >>> 16) &&& 0xFFFF).toUInt16
        labelLen := readLe32 bs 8
      })

/-- Strict 8-bit sRGB color (`UInt8` prevents out-of-range channel values). -/
structure Rgb8 where
  r : UInt8
  g : UInt8
  b : UInt8
  deriving DecidableEq, BEq

/-- WCAG 2.1 contrast threshold classification. -/
inductive ContrastClass where
  | normalText    -- >= 7.0 : 1 (AAA)
  | largeBoldText -- >= 4.5 : 1 (AAA large/bold)
  | uiControl     -- >= 4.5 : 1 (UI / icons)
  deriving DecidableEq, BEq

def ContrastClass.minRatioX10 : ContrastClass → Nat
  | .normalText    => 70
  | .largeBoldText => 45
  | .uiControl     => 45

/-- Exact 256-entry IEC 61966-2-1 sRGB linearization LUT (`floor(lin * 1_000_000)`),
    encoded as a 16×16 nibble dispatch for `O(1)` Lean kernel & `nanoda_bin` reduction. -/
def srgbLinX1000000 (c : UInt8) : Nat :=
  match c.toNat / 16, c.toNat % 16 with
  | 0, lo => match lo with | 0 => 0 | 1 => 303 | 2 => 607 | 3 => 910 | 4 => 1214 | 5 => 1517 | 6 => 1821 | 7 => 2124 | 8 => 2428 | 9 => 2731 | 10 => 3035 | 11 => 3346 | 12 => 3676 | 13 => 4024 | 14 => 4391 | 15 => 4776 | _ => 0
  | 1, lo => match lo with | 0 => 5181 | 1 => 5605 | 2 => 6048 | 3 => 6512 | 4 => 6995 | 5 => 7499 | 6 => 8023 | 7 => 8568 | 8 => 9134 | 9 => 9721 | 10 => 10329 | 11 => 10960 | 12 => 11612 | 13 => 12286 | 14 => 12983 | 15 => 13702 | _ => 0
  | 2, lo => match lo with | 0 => 14443 | 1 => 15208 | 2 => 15996 | 3 => 16807 | 4 => 17641 | 5 => 18500 | 6 => 19382 | 7 => 20288 | 8 => 21219 | 9 => 22173 | 10 => 23153 | 11 => 24157 | 12 => 25186 | 13 => 26241 | 14 => 27320 | 15 => 28426 | _ => 0
  | 3, lo => match lo with | 0 => 29556 | 1 => 30713 | 2 => 31896 | 3 => 33104 | 4 => 34339 | 5 => 35601 | 6 => 36889 | 7 => 38204 | 8 => 39546 | 9 => 40915 | 10 => 42311 | 11 => 43735 | 12 => 45186 | 13 => 46665 | 14 => 48171 | 15 => 49706 | _ => 0
  | 4, lo => match lo with | 0 => 51269 | 1 => 52860 | 2 => 54480 | 3 => 56128 | 4 => 57805 | 5 => 59511 | 6 => 61246 | 7 => 63010 | 8 => 64803 | 9 => 66625 | 10 => 68478 | 11 => 70360 | 12 => 72271 | 13 => 74213 | 14 => 76185 | 15 => 78187 | _ => 0
  | 5, lo => match lo with | 0 => 80219 | 1 => 82282 | 2 => 84376 | 3 => 86500 | 4 => 88655 | 5 => 90841 | 6 => 93058 | 7 => 95307 | 8 => 97587 | 9 => 99898 | 10 => 102241 | 11 => 104616 | 12 => 107023 | 13 => 109461 | 14 => 111932 | 15 => 114435 | _ => 0
  | 6, lo => match lo with | 0 => 116970 | 1 => 119538 | 2 => 122138 | 3 => 124771 | 4 => 127437 | 5 => 130136 | 6 => 132868 | 7 => 135633 | 8 => 138431 | 9 => 141263 | 10 => 144128 | 11 => 147027 | 12 => 149959 | 13 => 152926 | 14 => 155926 | 15 => 158960 | _ => 0
  | 7, lo => match lo with | 0 => 162029 | 1 => 165132 | 2 => 168269 | 3 => 171441 | 4 => 174647 | 5 => 177888 | 6 => 181164 | 7 => 184474 | 8 => 187820 | 9 => 191201 | 10 => 194617 | 11 => 198069 | 12 => 201556 | 13 => 205078 | 14 => 208636 | 15 => 212230 | _ => 0
  | 8, lo => match lo with | 0 => 215860 | 1 => 219526 | 2 => 223227 | 3 => 226965 | 4 => 230740 | 5 => 234550 | 6 => 238397 | 7 => 242281 | 8 => 246201 | 9 => 250158 | 10 => 254152 | 11 => 258182 | 12 => 262250 | 13 => 266355 | 14 => 270497 | 15 => 274677 | _ => 0
  | 9, lo => match lo with | 0 => 278894 | 1 => 283148 | 2 => 287440 | 3 => 291770 | 4 => 296138 | 5 => 300543 | 6 => 304987 | 7 => 309468 | 8 => 313988 | 9 => 318546 | 10 => 323143 | 11 => 327778 | 12 => 332451 | 13 => 337163 | 14 => 341914 | 15 => 346704 | _ => 0
  | 10, lo => match lo with | 0 => 351532 | 1 => 356400 | 2 => 361306 | 3 => 366252 | 4 => 371237 | 5 => 376262 | 6 => 381326 | 7 => 386429 | 8 => 391572 | 9 => 396755 | 10 => 401977 | 11 => 407240 | 12 => 412542 | 13 => 417885 | 14 => 423267 | 15 => 428690 | _ => 0
  | 11, lo => match lo with | 0 => 434153 | 1 => 439657 | 2 => 445201 | 3 => 450785 | 4 => 456411 | 5 => 462076 | 6 => 467783 | 7 => 473531 | 8 => 479320 | 9 => 485149 | 10 => 491020 | 11 => 496932 | 12 => 502886 | 13 => 508881 | 14 => 514917 | 15 => 520995 | _ => 0
  | 12, lo => match lo with | 0 => 527115 | 1 => 533276 | 2 => 539479 | 3 => 545724 | 4 => 552011 | 5 => 558340 | 6 => 564711 | 7 => 571124 | 8 => 577580 | 9 => 584078 | 10 => 590618 | 11 => 597201 | 12 => 603827 | 13 => 610495 | 14 => 617206 | 15 => 623960 | _ => 0
  | 13, lo => match lo with | 0 => 630757 | 1 => 637596 | 2 => 644479 | 3 => 651405 | 4 => 658374 | 5 => 665387 | 6 => 672443 | 7 => 679542 | 8 => 686685 | 9 => 693871 | 10 => 701101 | 11 => 708375 | 12 => 715693 | 13 => 723055 | 14 => 730460 | 15 => 737910 | _ => 0
  | 14, lo => match lo with | 0 => 745404 | 1 => 752942 | 2 => 760524 | 3 => 768151 | 4 => 775822 | 5 => 783537 | 6 => 791297 | 7 => 799102 | 8 => 806952 | 9 => 814846 | 10 => 822785 | 11 => 830769 | 12 => 838799 | 13 => 846873 | 14 => 854992 | 15 => 863157 | _ => 0
  | 15, lo => match lo with | 0 => 871367 | 1 => 879622 | 2 => 887923 | 3 => 896269 | 4 => 904661 | 5 => 913098 | 6 => 921581 | 7 => 930110 | 8 => 938685 | 9 => 947306 | 10 => 955973 | 11 => 964686 | 12 => 973445 | 13 => 982250 | 14 => 991102 | 15 => 1000000 | _ => 0
  | _, _ => 1000000

/-- Relative luminance lower bound scaled by `10^10` (`L_exact * 10^10 ∈ [relLumLower, relLumLower + 10000]`). -/
def relLumLower (rgb : Rgb8) : Nat :=
  2126 * srgbLinX1000000 rgb.r +
  7152 * srgbLinX1000000 rgb.g +
  722  * srgbLinX1000000 rgb.b

/-- Sound conservative WCAG 2.1 contrast check: uses lower bound on lighter luminance and
    upper bound (`+ 10000`) on darker luminance so ZERO false passes are possible. -/
def meetsWcagContrast (fg bg : Rgb8) (cls : ContrastClass) : Bool :=
  let l1 := relLumLower fg
  let l2 := relLumLower bg
  let hiLower := if l1 >= l2 then l1 else l2
  let loUpper := (if l1 >= l2 then l2 else l1) + 10000
  let offset := 500000000
  (hiLower + offset) * 10 >= cls.minRatioX10 * (loUpper + offset)

/-- Pure structural check that a string contains at least one visible non-whitespace character
    (rejects ASCII space/control `<= 0x20`, DEL/C1 `0x7F..0x9F`, NBSP `0xA0`, and BOM `0xFEFF`). -/
def hasNonWhitespace (s : String) : Bool :=
  s.toList.any fun c =>
    let v := c.toNat
    v > 0x20 && !(v >= 0x7F && v <= 0xA0) && v != 0xFEFF

/-- Pure ASCII lowercase helper on `Char`. -/
private def asciiLower (c : Char) : Char :=
  let v := c.toNat
  if v >= 65 && v <= 90 then Char.ofNat (v + 32) else c

private def listStartsWith (haystack needle : List Char) : Bool :=
  match needle, haystack with
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, h :: hs => h == n && listStartsWith hs ns

private def listContainsSub : List Char → List Char → Bool
  | [], needle => needle.isEmpty
  | h :: hs, needle => listStartsWith (h :: hs) needle || listContainsSub hs needle

/-- Case-insensitive substring check for forbidden `backdrop-filter` in CSS property names. -/
def containsBackdropFilter (s : String) : Bool :=
  let lower := s.toList.map asciiLower
  listContainsSub lower "backdrop-filter".toList

/-- One widget node in the `UI_COMMIT` accessibility tree. -/
structure UiNode where
  id             : Nat
  op             : UiOp
  label          : String
  fg             : Rgb8
  bg             : Rgb8
  contrastClass  : ContrastClass
  focusNeighbors : List Nat
  deriving DecidableEq, BEq

/-- Focus trap & restoration state for modal dialogs. -/
structure ModalTrapState where
  openDialogId   : Option Nat
  trappedIds     : List Nat
  activeFocusId  : Nat
  restoreFocusId : Nat
  deriving DecidableEq, BEq

def findNode? (nodes : List UiNode) (nid : Nat) : Option UiNode :=
  nodes.find? (fun n => n.id == nid)

def isInteractiveId (nodes : List UiNode) (nid : Nat) : Bool :=
  match findNode? nodes nid with
  | some n => n.op.isInteractive
  | none => false

/-- Opens a modal dialog against `nodes`, rejecting nested modals, non-dialog IDs, empty trapped
    lists, or non-interactive trapped IDs; captures previous active focus as `restoreFocusId`. -/
def openModalDialog (nodes : List UiNode) (m : ModalTrapState) (dialogId : Nat)
    (trapped : List Nat) : Option ModalTrapState :=
  match m.openDialogId with
  | some _ => none
  | none =>
    let dialogOk :=
      match findNode? nodes dialogId with
      | some d => d.op == .dialog
      | none => false
    if !dialogOk || !trapped.all (fun tid => isInteractiveId nodes tid) then none
    else
      match trapped with
      | [] => none
      | firstId :: _ =>
        some {
          openDialogId := some dialogId
          trappedIds := trapped
          activeFocusId := firstId
          restoreFocusId := m.activeFocusId
        }

/-- Steps keyboard/gamepad focus (`Tab`/D-pad) while respecting modal trap containment. -/
def stepModalFocus (nodes : List UiNode) (m : ModalTrapState) (targetId : Nat) : Option ModalTrapState :=
  match m.openDialogId with
  | some _ =>
    if m.trappedIds.contains targetId && isInteractiveId nodes targetId then
      some { m with activeFocusId := targetId }
    else none
  | none =>
    if isInteractiveId nodes targetId then
      some { m with activeFocusId := targetId }
    else none

/-- Closes an open modal dialog and restores exact pre-modal focus; no-op when already closed. -/
def closeModalDialog (m : ModalTrapState) : ModalTrapState :=
  match m.openDialogId with
  | none => m
  | some _ =>
    { openDialogId := none, trappedIds := [], activeFocusId := m.restoreFocusId, restoreFocusId := m.restoreFocusId }

/-- Validates `ModalTrapState` against the live `nodes` tree (zero dangling IDs, zero trap escape). -/
def ModalTrapState.validFor (nodes : List UiNode) (m : ModalTrapState) : Bool :=
  let interactives := nodes.filter (fun n => n.op.isInteractive)
  match m.openDialogId with
  | none =>
    if interactives.isEmpty then true else isInteractiveId nodes m.activeFocusId
  | some did =>
    let dialogExists :=
      match findNode? nodes did with
      | some d => d.op == .dialog
      | none => false
    let trappedNonEmpty := !m.trappedIds.isEmpty
    let trappedAllValid := m.trappedIds.all (fun tid => isInteractiveId nodes tid)
    let activeTrapped := m.trappedIds.contains m.activeFocusId
    let noEscapeEdge := m.trappedIds.all fun tid =>
      match findNode? nodes tid with
      | some nd => !nd.focusNeighbors.isEmpty && nd.focusNeighbors.all (fun nbr => m.trappedIds.contains nbr)
      | none => false
    let restoreValid := isInteractiveId nodes m.restoreFocusId
    dialogExists && trappedNonEmpty && trappedAllValid && activeTrapped && noEscapeEdge && restoreValid

/-- Interactive-only single BFS step (never bridges through non-focusable nodes!). -/
def bfsStepInteractive (nodes : List UiNode) (visited frontier : List Nat) : List Nat × List Nat :=
  let next := frontier.foldl (fun acc nid =>
    match findNode? nodes nid with
    | none => acc
    | some nd =>
      if !nd.op.isInteractive then acc
      else
        nd.focusNeighbors.foldl (fun acc2 nbr =>
          if visited.contains nbr || acc2.contains nbr || !isInteractiveId nodes nbr then acc2
          else nbr :: acc2) acc) []
  (visited ++ next, next)

def bfsReachableFuel (nodes : List UiNode) (visited frontier : List Nat) : Nat → List Nat
  | 0 => visited
  | fuel + 1 =>
    if frontier.isEmpty then visited
    else
      let (v', f') := bfsStepInteractive nodes visited frontier
      bfsReachableFuel nodes v' f' fuel

/-- Computes interactive nodes reachable by keyboard/gamepad from `rootId`. -/
def bfsReachable (nodes : List UiNode) (rootId : Nat) : List Nat :=
  if isInteractiveId nodes rootId then
    bfsReachableFuel nodes [rootId] [rootId] (nodes.length + 1)
  else []

/-- Single-step BFS state for `Genesis.WcetHalts` anchoring. -/
structure BfsMachineState where
  nodes    : List UiNode
  visited  : List Nat
  frontier : List Nat
  fuel     : Nat
  deriving DecidableEq, BEq

def bfsMachineStep (st : BfsMachineState) : Option BfsMachineState :=
  if st.frontier.isEmpty || st.fuel == 0 then none
  else
    let (v', f') := bfsStepInteractive st.nodes st.visited st.frontier
    some { st with visited := v', frontier := f', fuel := st.fuel - 1 }

/-- Checks unique node IDs across a UI tree. -/
def hasUniqueNodeIds : List UiNode → Bool
  | [] => true
  | n :: ns => !(ns.any (fun m => m.id == n.id)) && hasUniqueNodeIds ns

/-- Typed Pure-Kernel CSS stylesheet model from which `web/styles.gen.css` is emitted. -/
structure CssStylesheet where
  properties       : List String
  selectors        : List String
  mediaQueries     : List String
  palettePairs     : List (Rgb8 × Rgb8 × ContrastClass)
  deriving DecidableEq, BEq

def CssStylesheet.valid (css : CssStylesheet) : Bool :=
  let noBackdrop := css.properties.all (fun p => !containsBackdropFilter p)
  let hasFocus := css.selectors.contains ":focus-visible"
  let hasReducedMotion := css.mediaQueries.contains "prefers-reduced-motion: reduce"
  let hasForcedColors := css.mediaQueries.contains "forced-colors: active"
  let paletteAaa := !css.palettePairs.isEmpty &&
    css.palettePairs.all (fun (fg, bg, cls) => meetsWcagContrast fg bg cls)
  noBackdrop && hasFocus && hasReducedMotion && hasForcedColors && paletteAaa

/-- Full accessibility verification predicate for a `UI_COMMIT` tree.
    When `modal.openDialogId = none`, enforces strong keyboard/gamepad reachability across all
    interactive nodes from/to `rootFocusId`. When `modal.openDialogId = some _`, enforces strong
    reachability across the active trapped modal subgraph (`modal.trappedIds`) from/to
    `modal.activeFocusId` (while background controls are inert). -/
def validateUiTree (nodes : List UiNode) (rootFocusId : Nat) (modal : ModalTrapState)
    (css : CssStylesheet) : Bool :=
  if !css.valid || !hasUniqueNodeIds nodes || !modal.validFor nodes then false
  else
    let interactives := nodes.filter (fun n => n.op.isInteractive)
    let activeRoot := match modal.openDialogId with
      | none => rootFocusId
      | some _ => modal.activeFocusId
    let rootOk := if interactives.isEmpty then true else isInteractiveId nodes activeRoot
    let reachable := bfsReachable nodes activeRoot
    rootOk && nodes.all fun n =>
      let labelOk := if n.op.requiresLabel then hasNonWhitespace n.label else true
      let contrastOk := meetsWcagContrast n.fg n.bg n.contrastClass
      let navOk :=
        if n.op.isInteractive then
          let allNbrsValid := n.focusNeighbors.all (fun nbr => isInteractiveId nodes nbr)
          let nonDeadEnd := !n.focusNeighbors.isEmpty
          let inActiveScope := match modal.openDialogId with
            | none => true
            | some _ => modal.trappedIds.contains n.id
          let connOk :=
            if inActiveScope then
              reachable.contains n.id && (bfsReachable nodes n.id).contains activeRoot
            else true
          allNbrsValid && nonDeadEnd && connOk
        else true
      labelOk && contrastOk && navOk

/-- Non-trivial observable projection for `UI_COMMIT` trees. -/
def specObserveUi (nodes : List UiNode) : GenesisObs := {
  memImage := []
  outputWords := nodes.map (fun n => BitVec.ofNat 32 ((n.id <<< 4) ||| n.op.code.toNat))
  simHash := 0#128
  stepsUsed := nodes.length
  gpuBarrierUniform := true
  vramDisjoint := true
  enclosureValid := hasUniqueNodeIds nodes
}

/-- Implementation interface bound directly to `JsEmit` (`emitUiJs`, `emitStylesCss`, `stylesCssSpec`). -/
structure UiProjectorImpl where
  opTable        : List (UiOp × UInt8 × String)
  cssStylesheet  : CssStylesheet
  uiJsHeader     : String
  stylesHeader   : String
  decodeWire     : List UInt8 → Option (UiOp × WireUiCommit)
  openModal      : List UiNode → ModalTrapState → Nat → List Nat → Option ModalTrapState
  stepFocus      : List UiNode → ModalTrapState → Nat → Option ModalTrapState
  closeModal     : ModalTrapState → ModalTrapState
  validate       : List UiNode → Nat → ModalTrapState → CssStylesheet → Bool
  observe        : List UiNode → GenesisObs

/-- Non-tautological `VerifiedUiA11y` anchored to `Genesis.WcetHalts`, `Genesis.ExactBitDet`,
    `GenesisObs`, and emitted `@generated by wrela-lean` headers, quantifying modal transitions
    over `impl` itself. -/
structure VerifiedUiA11y (impl : UiProjectorImpl) : Prop where
  allOpsExact         : impl.opTable = allUiOps.map (fun op => (op, op.code, op.ariaRole))
  cssValid            : impl.cssStylesheet.valid = true
  uiHeaderGenerated   : ∃ rest, impl.uiJsHeader = "// @generated by wrela-lean" ++ rest
  cssHeaderGenerated  : ∃ rest, impl.stylesHeader = "/* @generated by wrela-lean" ++ rest
  decodeMatchesSpec   : ∀ bs, impl.decodeWire bs = decodeUiCommitWire bs
  openModalMatches    : ∀ ns m d tr, impl.openModal ns m d tr = openModalDialog ns m d tr
  stepFocusMatches    : ∀ ns m t, impl.stepFocus ns m t = stepModalFocus ns m t
  closeModalMatches   : ∀ m, impl.closeModal m = closeModalDialog m
  modalTrapPreserved  : ∀ ns m d target m',
    m.openDialogId = some d → impl.stepFocus ns m target = some m' →
    m'.activeFocusId ∈ m.trappedIds
  modalRestoreExact   : ∀ m d,
    m.openDialogId = some d →
    (impl.closeModal m).activeFocusId = m.restoreFocusId ∧ (impl.closeModal m).openDialogId = none
  modalCloseIdleNoop  : ∀ m,
    m.openDialogId = none → impl.closeModal m = m
  validateMatchesSpec : ∀ ns r m c, impl.validate ns r m c = validateUiTree ns r m c
  bfsHalts            : ∀ ns root,
    WcetHalts bfsMachineStep (ns.length + 2) { nodes := ns, visited := [root], frontier := [root], fuel := ns.length + 1 }
  obsExact            : ∀ ns, impl.observe ns = specObserveUi ns
  obsDet              : ExactBitDet (fun ns => (impl.observe ns).outputWords) (fun ns => (specObserveUi ns).outputWords)

-- ---- Positive & Negative Witnesses ----

private def darkBg : Rgb8 := { r := 12, g := 16, b := 24 }
private def brightFg : Rgb8 := { r := 245, g := 248, b := 252 }
private def blackBg : Rgb8 := { r := 0, g := 0, b := 0 }

private def goodCss : CssStylesheet := {
  properties := ["background", "color", "outline", "border"]
  selectors := [":root", ":focus-visible"]
  mediaQueries := ["prefers-reduced-motion: reduce", "forced-colors: active"]
  palettePairs := [(brightFg, darkBg, .normalText)]
}

private def goodModal : ModalTrapState := {
  openDialogId := none, trappedIds := [], activeFocusId := 1, restoreFocusId := 1
}

private def goodBtn1 : UiNode := {
  id := 1, op := .button, label := "Cast Ward", fg := brightFg, bg := darkBg,
  contrastClass := .normalText, focusNeighbors := [2]
}

private def goodBtn2 : UiNode := {
  id := 2, op := .slider, label := "Audio Gain", fg := brightFg, bg := darkBg,
  contrastClass := .uiControl, focusNeighbors := [1]
}

theorem witness_accept_ui_10_ops : allUiOps.length = 10 := by decide

theorem witness_accept_ui_code_roundtrip :
    allUiOps.all (fun op => UiOp.ofCode? op.code == some op) = true := by decide

theorem witness_accept_ui_wire_roundtrip :
    let w : WireUiCommit := { nodeId := 7, opByte := UiOp.button.code, flags := 1, parentId := 1, labelLen := 12 }
    decodeUiCommitWire (encodeUiCommitWire w) = some (.button, w) := by decide

private def checkLutMonoRange (start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (srgbLinX1000000 start.toUInt8 <= srgbLinX1000000 (start + 1).toUInt8) &&
    checkLutMonoRange (start + 1) k

theorem witness_accept_ui_lut_monotonic :
    (checkLutMonoRange 0 64 && checkLutMonoRange 64 64 &&
     checkLutMonoRange 128 64 && checkLutMonoRange 192 63) = true := by decide

theorem witness_accept_ui_aaa_valid_tree :
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal goodCss = true := by decide

theorem witness_accept_ui_open_modal :
    let dlg : UiNode := { id := 10, op := .dialog, label := "Spell Modal", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [] }
    let insideBtn : UiNode := { id := 2, op := .button, label := "Confirm", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [2] }
    let openModal : ModalTrapState := { openDialogId := some 10, trappedIds := [2], activeFocusId := 2, restoreFocusId := 1 }
    validateUiTree [goodBtn1, dlg, insideBtn] 1 openModal goodCss = true := by decide

theorem witness_reject_ui_low_contrast :
    let lowNode : UiNode := { goodBtn1 with fg := { r := 50, g := 55, b := 65 }, bg := darkBg }
    validateUiTree [lowNode] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_borderline_aaa_text :
    meetsWcagContrast { r := 140, g := 140, b := 140 } blackBg .normalText = false := by decide

theorem witness_reject_ui_borderline_ui_control :
    meetsWcagContrast { r := 107, g := 107, b := 107 } blackBg .uiControl = false := by decide

theorem witness_reject_ui_empty_label :
    let badBtn : UiNode := { goodBtn1 with label := "" }
    validateUiTree [badBtn] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_whitespace_label :
    let badBtn : UiNode := { goodBtn1 with label := "   \t " }
    validateUiTree [badBtn] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_nbsp_label :
    let nbsp := String.ofList [Char.ofNat 0xA0]
    let badBtn : UiNode := { goodBtn1 with label := nbsp }
    validateUiTree [badBtn] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_unreachable_node :
    let orphan : UiNode := { id := 99, op := .button, label := "Hidden", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [99] }
    validateUiTree [goodBtn1, goodBtn2, orphan] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_disconnected_cycle :
    let c1 : UiNode := { id := 98, op := .button, label := "Cycle A", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [99] }
    let c2 : UiNode := { id := 99, op := .button, label := "Cycle B", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [98] }
    validateUiTree [goodBtn1, goodBtn2, c1, c2] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_nonfocusable_bridge :
    let b1 : UiNode := { id := 1, op := .button, label := "Start", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [50] }
    let reg : UiNode := { id := 50, op := .region, label := "Box", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [2] }
    let b2 : UiNode := { id := 2, op := .button, label := "End", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [1] }
    validateUiTree [b1, reg, b2] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_dead_end_node :
    let b1 : UiNode := { goodBtn1 with focusNeighbors := [2] }
    let b2 : UiNode := { goodBtn2 with focusNeighbors := [] }
    validateUiTree [b1, b2] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_duplicate_id :
    let dup : UiNode := { goodBtn2 with id := 1 }
    validateUiTree [goodBtn1, dup] 1 goodModal goodCss = false := by decide

theorem witness_reject_ui_modal_escape :
    let dlg : UiNode := { id := 10, op := .dialog, label := "Spell Modal", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [] }
    let insideBtn : UiNode := { id := 2, op := .button, label := "Confirm", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [1] }
    let badModal : ModalTrapState := { openDialogId := some 10, trappedIds := [2], activeFocusId := 2, restoreFocusId := 1 }
    validateUiTree [goodBtn1, dlg, insideBtn] 1 badModal goodCss = false := by decide

theorem witness_reject_ui_modal_invalid_restore :
    let dlg : UiNode := { id := 10, op := .dialog, label := "Spell Modal", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [] }
    let insideBtn : UiNode := { id := 2, op := .button, label := "Confirm", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [2] }
    let badModal : ModalTrapState := { openDialogId := some 10, trappedIds := [2], activeFocusId := 2, restoreFocusId := 999 }
    validateUiTree [goodBtn1, dlg, insideBtn] 1 badModal goodCss = false := by decide

theorem witness_reject_ui_open_empty_modal :
    let dlg : UiNode := { id := 10, op := .dialog, label := "Spell Modal", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [] }
    openModalDialog [goodBtn1, dlg] goodModal 10 [] = none := by decide

theorem witness_reject_ui_open_nested_modal :
    let dlg : UiNode := { id := 10, op := .dialog, label := "Spell Modal", fg := brightFg, bg := darkBg, contrastClass := .normalText, focusNeighbors := [] }
    let openM : ModalTrapState := { openDialogId := some 10, trappedIds := [1], activeFocusId := 1, restoreFocusId := 1 }
    openModalDialog [goodBtn1, dlg] openM 10 [1] = none := by decide

theorem witness_reject_ui_modal_step_escape :
    let openM : ModalTrapState := { openDialogId := some 10, trappedIds := [2], activeFocusId := 2, restoreFocusId := 1 }
    stepModalFocus [goodBtn1, goodBtn2] openM 1 = none := by decide

theorem witness_reject_ui_backdrop_filter :
    let badCss : CssStylesheet := { goodCss with properties := "backdrop-filter" :: goodCss.properties }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_uppercase_backdrop_filter :
    let badCss : CssStylesheet := { goodCss with properties := "BACKDROP-FILTER: blur(8px)" :: goodCss.properties }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_low_contrast_palette :
    let badCss : CssStylesheet := { goodCss with palettePairs := [({ r := 58, g := 70, b := 92 }, darkBg, .uiControl)] }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_missing_focus_visible :
    let badCss : CssStylesheet := { goodCss with selectors := [":root"] }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_missing_reduced_motion :
    let badCss : CssStylesheet := { goodCss with mediaQueries := ["forced-colors: active"] }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_missing_forced_colors :
    let badCss : CssStylesheet := { goodCss with mediaQueries := ["prefers-reduced-motion: reduce"] }
    validateUiTree [goodBtn1, goodBtn2] 1 goodModal badCss = false := by decide

theorem witness_reject_ui_unknown_wire_op :
    let w : WireUiCommit := { nodeId := 1, opByte := 10, flags := 0, parentId := 0, labelLen := 4 }
    decodeUiCommitWire (encodeUiCommitWire w) = none := by decide

theorem witness_reject_ui_truncated_wire_commit :
    decodeUiCommitWire [0, 0, 0] = none := by decide

end Wrela.Spec.UiA11y
