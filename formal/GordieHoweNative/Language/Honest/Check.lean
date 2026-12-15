-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Honest.Exec

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Honest.Check`

The definitions of `GordieHowe.Language.Honest.Check` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Honest/Check.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export
/-- **The domain, modulus, sides and realization of a `mod_q`.** -/
structure ModParts where
  /-- The domain. -/
  d : ℕ
  /-- The modulus. -/
  q : ℕ
  /-- The left side. -/
  lhs : Expr
  /-- The right side. -/
  rhs : Expr
  /-- The realization. -/
  real : ModRealization
  deriving Inhabited

/-- **The parts of a `mod_q`**, none for any other predicate. -/
def PredBody.modParts? : PredBody → Option ModParts
  | .mod d q lhs rhs real => some ⟨d, q, lhs, rhs, real⟩
  | _ => none

/-- **Whether an expression is a leaf.** -/
def Expr.isLeaf : Expr → Bool
  | .leaf _ => true
  | _ => false

/-- **A MAC site**: the cross-field `equal` `pid`, one of its MAC checks over a field, over `x`'s
field (`xSide`) or over `y`'s field, and the check's tail `tail`. A MAC its `x` domain hosts has
one site, the check over `y`'s field; a MAC no domain hosts has two (compiler/mac.h, `mac_odd`).
The sites are read at the compiler's `macSite` structure records (`macSiteAt`), which take
`cross` from the cross-field `equal`'s body (`cross_eq`). -/
structure MacSite (ir : RealizedProgram) where
  /-- The cross-field `equal`. -/
  pid : ℕ
  /-- The cross-field `equal`'s record. -/
  cross : CrossPred
  /-- Whether the site is the check over `x`'s field. -/
  xSide : Bool
  /-- The tail of the site's check: the predicate the record names. The checks verify it at the
  pointer (`MacBaseFactsC.tail`, `macTailAtB`; `TwoMacFactsC.tail`, `macTailTwoB`). -/
  tail : ℕ
  /-- The record is predicate `pid`'s body. -/
  cross_eq : (ir.predicateT pid).body = .cross cross
  /-- The cross-field `equal` is realized by a MAC (a link has no MAC site). -/
  isMac : cross.real.isMac = true

/-- **The predicate of MAC site `st` is its cross-field `equal`.** -/
theorem MacSite.body_eq {ir : RealizedProgram} (st : ir.MacSite) :
    (ir.predicate st.pid).body = .cross st.cross := by
  rw [← predicateT_eq]
  exact st.cross_eq

/-- **The role of a predicate in a MAC** (the completeness step `CStep.macRow` names it): its
tail, its H predicate, the accumulator row (digit and one-digit tails), group `g`'s accumulator
row, the residues' Boolean check, the quotient-digit lookup (grouped tails), the quotient lookup
(the final quotient of a grouped tail, the quotient of a one-digit tail), the lower-digit and the
top-digit lookups and the no-wrap range (digit tails). -/
inductive MacRole where
  /-- The tail. -/
  | tail
  /-- The H predicate. -/
  | h
  /-- The accumulator row of a digit or one-digit tail. -/
  | accRow
  /-- The accumulator row of group `g` of a grouped tail. -/
  | groupRow (g : ℕ)
  /-- The residues' Boolean check of a grouped tail. -/
  | residues
  /-- The quotient-digit lookup of a grouped tail. -/
  | gqLookup
  /-- The quotient lookup of a grouped or a one-digit tail. -/
  | quotLookup
  /-- The lower-digit lookup of a digit tail. -/
  | lowLookup
  /-- The top-digit lookup of a digit tail. -/
  | topLookup
  /-- The no-wrap range of a digit tail. -/
  | wrap
  deriving Repr, DecidableEq, Inhabited

/-- **The role of a predicate at a MAC site with the modular tail** (the completeness step
`CStep.modularRow` names it): the tail's rows, the Boolean type predicate of its carries, or the
realization's H predicate. -/
inductive ModularRole where
  /-- The rows. -/
  | rows
  /-- The Boolean type predicate of the carries. -/
  | carryBool
  /-- The H predicate. -/
  | h
  deriving Repr, DecidableEq, Inhabited

section

variable {ir : RealizedProgram} {primeNodes : ℕ → List String}
  {L : ℕ → ℕ → Option Ivl}

/-- **The MAC of a cross-field `equal` has a tail with a blind** (`false` at the modular
tail). -/
def CrossPred.hasBlindB (c : CrossPred) : Bool :=
  match c.mac.tail with
  | .hosted _ => true
  | .twoTail _ => true
  | .modular _ => false

/-- **The MAC of a cross-field `equal` has a tail with a blind for `x`'s field**, so no domain
hosts it (`false` at the modular tail). -/
def CrossPred.hasBlindXB (c : CrossPred) : Bool :=
  match c.mac.tail with
  | .hosted _ => false
  | .twoTail _ => true
  | .modular _ => false

/-- **The H predicate of the MAC of a cross-field `equal` is `q`** (`MacRealization.hPredIs`). -/
def CrossPred.hPredIsB (c : CrossPred) (q : ℕ) : Bool := c.mac.hPredIs q

/-- **The number of sites of the MAC of a cross-field `equal`**: `2` where no domain hosts the
MAC (`blindX`; a `macSite` record's tails are `x`'s, then `y`'s), else `1`. -/
def CrossPred.ySlot (c : CrossPred) : ℕ := if c.hasBlindXB then 2 else 1

section Parts

variable (ir)

/-- **Site `i` of `macSite` record `g`**, as a check whose failure names the record and the slot:
the cross-field `equal` `preds[0]`, realized by a MAC, the tail `preds[i]` (`i ≥ 1`), the check
over `x`'s field where `i = 1` and no domain hosts the MAC. -/
def macSiteAtE (S : Structure) (g i : ℕ) : Except StructFailure ir.MacSite :=
  match S.gadgets[g]? with
  | none => .error ⟨g, 0, .noRecord⟩
  | some G =>
    match G.kind with
    | .macSite =>
      match G.preds[0]?, G.preds[i]? with
      | some p, some t =>
        if i = 0 then .error ⟨g, i, .noSlot⟩
        else
          match h : (ir.predicateT p).body with
          | .cross c =>
            if hm : c.real.isMac = true then .ok ⟨p, c, i == 1 && c.hasBlindXB, t, h, hm⟩
            else .error ⟨g, 0, .notCross⟩
          | _ => .error ⟨g, 0, .notCross⟩
      | _, _ => .error ⟨g, i, .noSlot⟩
    | _ => .error ⟨g, 0, .notMacSite⟩

/-- **Site `i` of `macSite` record `g`** (`macSiteAtE`, forgetting the failure). -/
def macSiteAt (S : Structure) (g i : ℕ) : Option ir.MacSite := (ir.macSiteAtE S g i).toOption

/-- **The domain of MAC site `st`**: the `x` domain for the check over `x`'s field, the `y` domain
otherwise. -/
def MacSite.dom {ir : RealizedProgram} (st : ir.MacSite) : ℕ :=
  if st.xSide then st.cross.dx else st.cross.dy

/-- **The operand of MAC site `st`**: the `x` operand for the check over `x`'s field, the `y`
operand otherwise. -/
def MacSite.op {ir : RealizedProgram} (st : ir.MacSite) : Expr :=
  if st.xSide then st.cross.x else st.cross.y

/-- **The blind of MAC site `st`**: `blindX` for the check over `x`'s field, `blind` otherwise. -/
def MacSite.blind {ir : RealizedProgram} (st : ir.MacSite) : ℕ :=
  match st.cross.mac.tail with
  | .hosted t => t.blind
  | .twoTail t => if st.xSide then t.blindX else t.blind
  | .modular _ => 0

/-- **The operand a MAC tail `pr` checks**: the operand of its left side's MAC convolution. -/
def tailOperandOf (pr : Predicate) : Expr :=
  match pr.body with
  | .mod _ _ (.add _ (.apply _ z')) _ _ => z'
  | _ => default

/-- **The operand `z'` of a check of MAC site `st` reads the site's operand**: padded by zeros to
`chunks · width` coordinates (`zeroPadB`) where `x`'s domain hosts the MAC; the operand itself where
no domain does. -/
def macOpOkB (st : ir.MacSite) (z' : Expr) : Bool :=
  match st.cross.mac.tail with
  | .hosted _ => ir.zeroPadB (ir.domainField (st.dom))
      (st.cross.mac.chunks * st.cross.mac.width) z' (st.op)
  | .twoTail _ => z'.beq (st.op)
  | .modular _ => false

/-- **The operand the tail of MAC site `st` checks** (`tailOperandOf`). -/
def macCheckOp (st : ir.MacSite) : Expr := tailOperandOf (ir.predicateT (st.tail))

/-- **The parts of the tail of the MAC of `st`.** -/
def macTailParts (st : ir.MacSite) : ModParts :=
  (ir.predicateT (st.tail)).body.modParts?.getD default

/-- **The units of the tail of the MAC of `st`.** -/
def macUnitsAt (st : ir.MacSite) : MacUnits :=
  (macUnits? (ir.macTailParts st).lhs).getD ⟨0, 0, 0, 0, [], default⟩

/-- **The largest entry of the MAC convolution's matrices** of the tail of `st`
(`macConvMax?`, `0` when none). -/
def macConvMaxAt (st : ir.MacSite) : ℕ :=
  (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).getD 0

variable (primeNodes) in
/-- **The MAC check over the field of site `st`** (`MacFieldCheck`): the check over `y`'s field
with its blind (`macBlindCoreB`) where the `x` domain hosts the MAC; where no domain hosts it, the
check over either field, of odd characteristic (`MacOddFieldOk` with the site's tail,
`macOddFieldAtB`, at the values' intervals of the structure records `S`, `srcLeafIvl`), both
operands' domains of characteristic above `1`. -/
def macFieldCheckB (S : Structure) (st : ir.MacSite) : Bool :=
  match st.cross.mac.tail with
  | .hosted _ => !st.xSide &&
      ir.macBlindCoreB (st.dom) (st.blind) st.cross.mac
  | .twoTail _ => ir.macOddFieldAtB (ir.srcLeafIvl primeNodes S) st.pid (st.dom)
        (st.op) (st.blind) st.cross.mac (st.tail) &&
        decide (MacChars ir st.cross.dx st.cross.dy)
  | .modular _ => false

end Parts

section Grouped

variable (ir)

/-- **The grouping of the tail of the MAC of `st`.** -/
def macGrouping (st : ir.MacSite) : GroupedMod := (ir.macTailParts st).real.grouped.getD default

/-- **The accumulators of the grouped tail of `st`.** -/
def macGroupAcc (st : ir.MacSite) : ℕ :=
  match (ir.macGrouping st).accumulators with
  | some (.leaf a) => a
  | _ => 0

/-- **The quotient digits of the grouped tail of `st`.** -/
def macGroupGq (st : ir.MacSite) : ℕ :=
  match (ir.macGrouping st).groupDigits with
  | .leaf g => g
  | _ => 0

end Grouped

section Digits

variable (ir)

/-- **The lower digit of the digit tail of `st`**: the first of its two digits. -/
def macLow (st : ir.MacSite) : ℕ :=
  match (ir.macTailParts st).real.digits with
  | [.leaf l, _] => l
  | _ => 0

/-- **The derived top digit of the digit tail of `st`**: the second of its two digits. -/
def macTop (st : ir.MacSite) : Expr :=
  match (ir.macTailParts st).real.digits with
  | [_, t] => t
  | _ => default

/-- **The accumulator of the digit tail of `st`** (`digitsAcc`). -/
def macDigitsAcc (st : ir.MacSite) : ℕ := ir.digitsAcc (ir.macTailParts st).real

/-- **The no-wrap range's expression of the digit tail of `st`**: `2 low + 2 B top`. -/
def macWrapExpr (st : ir.MacSite) : Expr :=
  .add (.scale (.const 2) (.leaf (ir.macLow st)))
    (.scale (.const (2 * (ir.macTailParts st).real.radix)) (ir.macTop st))

end Digits

section OneDigit

variable (ir)

/-- **The accumulator of the one-digit tail of `st`** (`oneDigitAcc`). -/
def macOneAcc (st : ir.MacSite) : ℕ := ir.oneDigitAcc (ir.macTailParts st).real

end OneDigit


section Groups

variable (ir)

/-- **A group without a late histogram reads no late value, nor do its table's rows**
(`CompletionFacts.staticGroups`), as a check at a program reader. -/
def PReader.staticGroupNoLateB (ir : RealizedProgram) [r : PReader] (t g : ℕ) : Bool :=
  match (ir.groupOf t g).lateMult with
  | none => (ir.members t g).all (fun m =>
        (ir.exprNodes (ir.needleExpr m.pred m.needle)).all (PReader.noLateReadB ir)) &&
      (ir.groupOf t g).staticMult.toList.all (PReader.noLateReadB ir) &&
      (ir.tableRowReads t).all (PReader.noLateReadB ir)
  | some _ => true

/-- **A group without a late histogram reads no late value, nor do its table's rows**
(`CompletionFacts.staticGroups`), as a check (`PReader.staticGroupNoLateB` at the program). -/
def staticGroupNoLateB (t g : ℕ) : Bool := @PReader.staticGroupNoLateB ir (PReader.ofProgram ir) t g

/-- **A property of every group of every table**, as a check. -/
def allGroupsB (P : ℕ → ℕ → Bool) : Bool :=
  (List.range ir.tables.length).all fun t => (List.range (ir.groupCountOf t)).all (P t)

end Groups

section Values

variable (ir)

/-- **A property of every predicate of the program**, as a check. -/
def allPredsB (P : ℕ → Bool) : Bool := (List.range ir.predicates.length).all P

/-- **Every blind of a cross-field `equal`'s MAC is the pad copy `polynomialBits` of its tag's pad**
(`BlindsArePadCopies`), as a check at predicate `q`: a committed cell of a domain of the program at
each of its `width` coordinates, the tag's pad a cell of its domain at coordinate `0`. -/
def blindsB (q : ℕ) : Bool :=
  match (ir.predicateT q).body with
  | .cross ⟨_, _, _, _, _, .mac real⟩ =>
    real.tail.blinds.all fun b =>
      ir.isPadCopyB b real.tag PadCopyMap.polynomialBits &&
        decide ((ir.value b).domain < ir.domains.length) &&
        decide (b < ir.values.length) && ir.isCellValue (ir.value b).domain b &&
        decide (real.width ≤ (ir.value b).size) &&
        decide ((ir.value real.tag).domain < ir.domains.length) &&
        decide (real.tag < ir.values.length) &&
        !ir.isCellValue (ir.value real.tag).domain real.tag &&
        ir.isLateOf (ir.value real.tag).domain real.tag &&
        decide (0 < (ir.value real.tag).size)
  | _ => true

/-- **A two-pad copy has its range message**, as a check at value `v`: if `v` is a pad copy
`padCopy u .modularBits`, exactly one range message follows `u` (`rangeAfterOneB`). -/
def modularCopyB (v : ℕ) : Bool :=
  match (ir.value v).kind with
  | .padCopy u m => m != PadCopyMap.modularBits || ir.rangeAfterOneB u
  | _ => true

/-- **Every range message is the quotient message of exactly one modular tail**, as a check. It
holds at a program without range messages. -/
def rangeTailsB : Bool :=
  (List.range ir.rangeMessages.length).all fun r =>
    ir.modularSites.countP (fun s => s.tail.quotient == r) == 1

/-- **`NoGenRead`, through the reads table**, at a program reader. -/
def PReader.noGenReadB (ir : RealizedProgram) [r : PReader] (w : ℕ) : Bool :=
  (r.reads w).all fun rd =>
    match rd with
    | .late u => !decide (u < r.nValues ∧ PReader.IsLate ir u) || decide (PReader.IsSourceValue u)
    | .range _ => false
    | _ => true

/-- **`NoGenPred`, as a check**, through the closure table (`predNodesM`), at a program reader. -/
def PReader.noGenPredB (ir : RealizedProgram) [PReader] (b : PredBody) : Bool :=
  (PReader.predNodesM ir b).all (PReader.noGenReadB ir)

/-- **`NoGenRead`, as a check**, through the reads table (`PReader.noGenReadB` at the
program). -/
def noGenReadB (w : ℕ) : Bool := @PReader.noGenReadB ir (PReader.ofProgram ir) w

/-- **`NoGenPred`, as a check**, through the closure table (`PReader.noGenPredB` at the
program). -/
def noGenPredB (b : PredBody) : Bool := @PReader.noGenPredB ir (PReader.ofProgram ir) b

end Values

section Honest

variable (ir)

variable (L) in
/-- **The cross-field `equal` of MAC site `st` is a source predicate and the site's operand reads
within `[0, 1]` by the source values' intervals** (the facts of `MacBaseC.ofB_ivl`), as a check at
the values' intervals `L`. -/
def macIvlAtB (st : ir.MacSite) : Bool :=
  ir.inSource (ir.predicateT st.pid) &&
    decide (IvlWithin (ir.srcIvl L (ir.domainField (st.dom)) (ir.macCheckOp st)) 0 1)

variable (L) in
/-- **The cross-field `equal` of MAC site `st` is a source predicate and the site's operand reads
within `[0, 1]` by the source values' intervals** (`macIvlAtB`), at a program reader. -/
def PReader.macIvlAtB (ir : RealizedProgram) [r : PReader] (st : ir.MacSite) : Bool :=
  ir.inSource (r.predicate st.pid) &&
    decide (IvlWithin (PReader.srcIvl L ir (ir.domainField (st.dom))
      (ir.macCheckOp st)) 0 1)

variable (primeNodes) in
/-- **`macIvlAtB` at the values' intervals `srcLeafIvl` of the structure records `S`.** -/
def macIvlB (S : Structure) (st : ir.MacSite) : Bool := ir.macIvlAtB (ir.srcLeafIvl primeNodes S) st

/-- **A late member of a mixed group at the late histogram `v` of table `t` reads a digit of the
digit tail of `st`**, as a check. -/
def lateMemberAtB (st : ir.MacSite) (t v : ℕ) (m : Member) : Bool :=
  decide (ir.chalField (ir.alphaOf t) = ir.domainField (st.dom)) &&
    decide (m.first + m.count ≤ (ir.macUnitsAt st).width) &&
    (((ir.needleExpr m.pred m.needle).beq (.leaf (ir.macLow st)) &&
        decide ((ir.macTailParts st).real.radix ≤ (ir.value v).size)) ||
      (ir.needleExpr m.pred m.needle).beq (ir.macTop st))

/-- **A late member of a mixed group reads the quotient of the one-digit tail of `st`**, as a check at table `t`. -/
def lateMemberOneAtB (st : ir.MacSite) (t : ℕ) (m : Member) : Bool :=
  decide (ir.chalField (ir.alphaOf t) = ir.domainField (st.dom)) &&
    decide (m.first + m.count ≤ (ir.macUnitsAt st).width) &&
    (ir.needleExpr m.pred m.needle).beq (ir.macTailParts st).real.quotExpr

/-- **The bound on the honest quotient of the one-digit tail of `st`**. -/
def macQuotMax (st : ir.MacSite) : ℕ := (1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) / 2

/-- **The bound on the honest top digit of the digit tail of `st`**. -/
def macTopMax (st : ir.MacSite) : ℕ :=
  (1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) / 2 / (ir.macTailParts st).real.radix

end Honest

end

end GordieHowe.RealizedProgram
