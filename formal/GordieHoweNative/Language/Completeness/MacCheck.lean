-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Completeness.Committed
public import GordieHoweNative.Language.Honest.Check

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Completeness.MacCheck`

The definitions of `GordieHowe.Language.Completeness.MacCheck` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Completeness/MacCheck.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export
section

variable {ir : RealizedProgram} {primeNodes : ℕ → List String} {S : Structure}

/-- **The facts of the MAC of site `st` with its tail, at the certificate's generators `G`**
(`MacBaseC`): the site's check (`macFieldCheckB`), a blind, a tail (`macTailAtB`) that is a
`mod_2` of the `y` domain in the MAC unit form with a leaf on the right; the tag late, of one
coordinate; the operands, the unit's operand and the weights reading no late value; the blind
the tag's pad copy; the MAC field of characteristic `2` holding the weights at the MAC's key form,
of the units' width. -/
structure MacBaseFactsC (S : Structure) (G : Gens) (st : ir.MacSite) : Prop where
  lt : st.pid < ir.predicates.length
  side : ir.macFieldCheckB primeNodes S st = true
  blind : st.cross.hasBlindB = true
  tail : ir.macTailAtB st.pid (st.dom) (ir.macCheckOp st) (st.blind)
    st.cross.mac (st.tail) = true
  opOk : ir.macOpOkB st (ir.macCheckOp st) = true
  dyLt : st.dom < ir.domains.length
  opExpr : ir.ExprOk (ir.domainField (st.dom)) (ir.macCheckOp st)
  tailMod : (ir.predicateT (st.tail)).body.modParts?.isSome = true
  tailD : (ir.macTailParts st).d = (st.dom)
  tailQ : (ir.macTailParts st).q = 2
  tailR : (ir.macTailParts st).rhs.isLeaf = true
  units : (macUnits? (ir.macTailParts st).lhs).isSome = true
  tagGen : G.at st.cross.mac.tag = .tag st.pid
  tagNotSource : ¬ ir.IsSourceValue st.cross.mac.tag
  tagLate : ir.IsLate st.cross.mac.tag
  tag1 : (ir.value st.cross.mac.tag).size = 1
  xNoLate : ∀ v ∈ ir.exprNodes st.cross.x, ir.noLateReadB v = true
  yNoLate : ∀ v ∈ ir.exprNodes st.cross.y, ir.noLateReadB v = true
  opNoLate : ∀ v ∈ ir.exprNodes (ir.macUnitsAt st).operand, ir.noLateReadB v = true
  weightsNoLate : ir.noLateReadB (ir.macUnitsAt st).weights = true
  blindCopy : ir.isPadCopyB (st.blind) st.cross.mac.tag .polynomialBits = true
  macChar : ir.charOf st.cross.mac.macField = 2
  weightsField : ir.valueField (ir.macUnitsAt st).weights = st.cross.mac.macField
  width : (ir.macUnitsAt st).width = st.cross.mac.width

/-- **`MacBaseFactsC` is decidable**, as the conjunction of its fields. -/
instance (S : Structure) (G : Gens) (st : ir.MacSite) :
    Decidable (ir.MacBaseFactsC (primeNodes := primeNodes) S G st) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩⟩

variable (ir primeNodes) in
/-- **The MAC of site `st` with its tail at the generators `G`, as a check** (`MacBaseFactsC`). -/
def macBaseCB (S : Structure) (G : Gens) (st : ir.MacSite) : Bool :=
  decide (ir.MacBaseFactsC (primeNodes := primeNodes) S G st)

/-- **`MacBaseFactsC`, decided at a program reader**: its fields' decisions in their order, the
values, the predicates and the reads through the reader (`macBaseB_ofProgram`). -/
def PReader.macBaseB (ir : RealizedProgram) [r : PReader] (primeNodes : ℕ → List String) (S : Structure) (G : Gens)
    (st : ir.MacSite) : Bool :=
  decide (st.pid < r.nPreds) &&
    ir.macFieldCheckB primeNodes S st &&
    st.cross.hasBlindB &&
    ir.macTailAtB st.pid (st.dom) (ir.macCheckOp st) (st.blind)
      st.cross.mac (st.tail) &&
    ir.macOpOkB st (ir.macCheckOp st) && decide (st.dom < ir.domains.length) &&
    decide (ir.ExprOk (ir.domainField (st.dom)) (ir.macCheckOp st)) &&
    (r.predicate (st.tail)).body.modParts?.isSome &&
    decide ((ir.macTailParts st).d = (st.dom)) && decide ((ir.macTailParts st).q = 2) &&
    (ir.macTailParts st).rhs.isLeaf && (macUnits? (ir.macTailParts st).lhs).isSome &&
    decide (G.at st.cross.mac.tag = .tag st.pid) &&
    !decide (PReader.IsSourceValue st.cross.mac.tag) &&
    decide (PReader.IsLate ir st.cross.mac.tag) &&
    decide ((r.value st.cross.mac.tag).size = 1) &&
    (ir.exprNodes st.cross.x).all (PReader.noLateReadB ir) &&
    (ir.exprNodes st.cross.y).all (PReader.noLateReadB ir) &&
    (ir.exprNodes (ir.macUnitsAt st).operand).all (PReader.noLateReadB ir) &&
    PReader.noLateReadB ir (ir.macUnitsAt st).weights &&
    ir.isPadCopyB (st.blind) st.cross.mac.tag PadCopyMap.polynomialBits &&
    decide (ir.charOf st.cross.mac.macField = 2) &&
    decide (ir.valueField (ir.macUnitsAt st).weights = st.cross.mac.macField) &&
    decide ((ir.macUnitsAt st).width = st.cross.mac.width)

/-- **The facts of the ungrouped digit tail of the MAC of `st`, at the certificate's generators
`G`** (`DigitsMacC`): the digit form with the digits
`[low, top]`, the accumulator committing the left side and the top digit derived; the accumulator
and the lower digit late values of the `y` domain's field of the units' width; the left side reading
no late value; the convolutions, the accumulator and the radix fitting the characteristic; the
lookups on the digits and the no-wrap range having room. -/
structure DigitsMacFactsC (G : Gens) (st : ir.MacSite) : Prop where
  tailForm : (ir.macTailParts st).real.isDigitsTail = true
  two : (match (ir.macTailParts st).real.digits with
      | [.leaf _, _] => true
      | _ => false) = true
  derived : ir.topDerivedB (st.dom) 2 (ir.macTailParts st).rhs
    (ir.macTailParts st).real (ir.macDigitsAcc st) = true
  accGen : G.at (ir.macDigitsAcc st) = .digitsAcc (st.tail)
  accNotSource : ¬ ir.IsSourceValue (ir.macDigitsAcc st)
  accLt : ir.macDigitsAcc st < ir.values.length
  accLate : ir.IsLate (ir.macDigitsAcc st)
  accField : ir.valueField (ir.macDigitsAcc st) = ir.domainField (st.dom)
  lowGen : G.at (ir.macLow st) = .lowDigit (st.tail) 0
  lowNotSource : ¬ ir.IsSourceValue (ir.macLow st)
  lowLt : ir.macLow st < ir.values.length
  lowLate : ir.IsLate (ir.macLow st)
  lowField : ir.valueField (ir.macLow st) = ir.domainField (st.dom)
  lowSize : (ir.value (ir.macLow st)).size = (ir.macUnitsAt st).width
  accSize : (ir.value (ir.macDigitsAcc st)).size = (ir.macUnitsAt st).width
  topLen : ir.exprLen (ir.macTop st) = (ir.macUnitsAt st).width
  lNoLate : ∀ v ∈ ir.exprNodes (ir.macTailParts st).lhs, ir.noLateReadB v = true
  hw : 0 < (ir.macUnitsAt st).width
  conv : (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).isSome = true
  convFit : 2 * (ir.macUnitsAt st).width < ir.charOf (ir.domainField (st.dom))
  accMax : 1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st <
      ir.charOf (ir.domainField (st.dom))
  radixPos : 0 < (ir.macTailParts st).real.radix
  radixChar : 2 * (ir.macTailParts st).real.radix < ir.charOf (ir.domainField (st.dom))
  lowRoom : ir.digitsRoomB (ir.macLow st) (st.dom) (ir.macTailParts st).real.radix = true
  topRoom : ir.topRoomB (ir.macTop st) (st.dom)
      ((1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) /
        (2 * (ir.macTailParts st).real.radix)) = true
  wrapRoom : ir.wrapRoomB (ir.macWrapExpr st) (st.dom)
      (1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) = true

/-- **`DigitsMacFactsC` is decidable**, as the conjunction of its fields. -/
instance (G : Gens) (st : ir.MacSite) : Decidable (ir.DigitsMacFactsC G st) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩⟩

/-- **`DigitsMacFactsC`, decided at a program reader**: its fields' decisions in their order, the
values and the reads through the reader (`digitsMacB_ofProgram`). -/
def PReader.digitsMacB (ir : RealizedProgram) [r : PReader] (G : Gens) (st : ir.MacSite) : Bool :=
  (ir.macTailParts st).real.isDigitsTail &&
    (match (ir.macTailParts st).real.digits with
      | [.leaf _, _] => true
      | _ => false) &&
    ir.topDerivedB (st.dom) 2 (ir.macTailParts st).rhs (ir.macTailParts st).real
      (ir.macDigitsAcc st) &&
    decide (G.at (ir.macDigitsAcc st) = .digitsAcc (st.tail)) &&
    !decide (PReader.IsSourceValue (ir.macDigitsAcc st)) &&
    decide (ir.macDigitsAcc st < r.nValues) && decide (PReader.IsLate ir (ir.macDigitsAcc st)) &&
    decide (ir.valueField (ir.macDigitsAcc st) = ir.domainField (st.dom)) &&
    decide (G.at (ir.macLow st) = .lowDigit (st.tail) 0) &&
    !decide (PReader.IsSourceValue (ir.macLow st)) && decide (ir.macLow st < r.nValues) &&
    decide (PReader.IsLate ir (ir.macLow st)) &&
    decide (ir.valueField (ir.macLow st) = ir.domainField (st.dom)) &&
    decide ((r.value (ir.macLow st)).size = (ir.macUnitsAt st).width) &&
    decide ((r.value (ir.macDigitsAcc st)).size = (ir.macUnitsAt st).width) &&
    decide (ir.exprLen (ir.macTop st) = (ir.macUnitsAt st).width) &&
    (ir.exprNodes (ir.macTailParts st).lhs).all (PReader.noLateReadB ir) &&
    decide (0 < (ir.macUnitsAt st).width) &&
    (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).isSome &&
    decide (2 * (ir.macUnitsAt st).width < ir.charOf (ir.domainField (st.dom))) &&
    decide (1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st <
      ir.charOf (ir.domainField (st.dom))) &&
    decide (0 < (ir.macTailParts st).real.radix) &&
    decide (2 * (ir.macTailParts st).real.radix < ir.charOf (ir.domainField (st.dom))) &&
    ir.digitsRoomB (ir.macLow st) (st.dom) (ir.macTailParts st).real.radix &&
    ir.topRoomB (ir.macTop st) (st.dom)
      ((1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) /
        (2 * (ir.macTailParts st).real.radix)) &&
    ir.wrapRoomB (ir.macWrapExpr st) (st.dom)
      (1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st)

variable (ir) in
/-- **The ungrouped digit tail of the MAC of `st` at the generators `G`, as a check**
(`DigitsMacFactsC`). -/
def digitsMacCB (G : Gens) (st : ir.MacSite) : Bool := decide (ir.DigitsMacFactsC G st)

/-- **The facts of the one-digit tail of the MAC of `st`, at the certificate's generators `G`**
(`OneDigitMacC`): the one-digit form, its quotient derived from the accumulator,
which commits the left side; the accumulator a late value of the `y` domain's field of the units'
width; the left side reading no late value; the convolutions and the accumulator fitting the
characteristic; the lookups on the quotient having room. -/
structure OneDigitMacFactsC (G : Gens) (st : ir.MacSite) : Prop where
  tailForm : (ir.macTailParts st).real.isOneDigitTail = true
  derived : ir.quotAccShapeB (st.dom) 2 (ir.macTailParts st).rhs
    (ir.macTailParts st).real = true
  accGen : G.at (ir.macOneAcc st) = .digitsAcc (st.tail)
  accNotSource : ¬ ir.IsSourceValue (ir.macOneAcc st)
  accLt : ir.macOneAcc st < ir.values.length
  accLate : ir.IsLate (ir.macOneAcc st)
  accField : ir.valueField (ir.macOneAcc st) = ir.domainField (st.dom)
  accSize : (ir.value (ir.macOneAcc st)).size = (ir.macUnitsAt st).width
  quotLen : ir.exprLen (ir.macTailParts st).real.quotExpr = (ir.macUnitsAt st).width
  lNoLate : ∀ v ∈ ir.exprNodes (ir.macTailParts st).lhs, ir.noLateReadB v = true
  hw : 0 < (ir.macUnitsAt st).width
  conv : (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).isSome = true
  convFit : 2 * (ir.macUnitsAt st).width < ir.charOf (ir.domainField (st.dom))
  accMax : 1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st <
      ir.charOf (ir.domainField (st.dom))
  quotRoom : ir.topRoomB (ir.macTailParts st).real.quotExpr (st.dom)
      ((1 + (ir.macUnitsAt st).chunks * ir.macConvMaxAt st) / 2) = true

/-- **`OneDigitMacFactsC` is decidable**, as the conjunction of its fields. -/
instance (G : Gens) (st : ir.MacSite) : Decidable (ir.OneDigitMacFactsC G st) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩⟩

variable (ir) in
/-- **The one-digit tail of the MAC of `st` at the generators `G`, as a check**
(`OneDigitMacFactsC`). -/
def oneDigitMacCB (G : Gens) (st : ir.MacSite) : Bool := decide (ir.OneDigitMacFactsC G st)

/-- **The facts of the grouped tail of the MAC of `st`, at the certificate's generators `G`**
(`GroupedMacC`): the grouped form, the accumulators
and the quotient digits leaves, late values of the `y` domain's field; the groups' sums fit the
digits; the lookups on the digits and the final quotient have room. -/
structure GroupedMacFactsC (G : Gens) (st : ir.MacSite) : Prop where
  grouped : (ir.macTailParts st).real.grouped.isSome = true
  core : ir.groupedCoreB (st.dom) 2 st.cross.mac.keys
    st.cross.mac.key (ir.macTailParts st).lhs (ir.macTailParts st).rhs
    (ir.macTailParts st).real = true
  quotRange : ir.groupedQuotRangeB (st.dom) (ir.macTailParts st).lhs
    (ir.macTailParts st).real = true
  accLeaf : (match (ir.macGrouping st).accumulators with
      | some (.leaf _) => true
      | _ => false) = true
  gqLeaf : (match (ir.macGrouping st).groupDigits with
      | .leaf _ => true
      | _ => false) = true
  accGen : G.at (ir.macGroupAcc st) = .acc (st.tail)
  accNotSource : ¬ ir.IsSourceValue (ir.macGroupAcc st)
  accLt : ir.macGroupAcc st < ir.values.length
  accLate : ir.IsLate (ir.macGroupAcc st)
  accField : ir.valueField (ir.macGroupAcc st) = ir.domainField (st.dom)
  gqGen : G.at (ir.macGroupGq st) = .quotDigit (st.tail)
  gqNotSource : ¬ ir.IsSourceValue (ir.macGroupGq st)
  gqLt : ir.macGroupGq st < ir.values.length
  gqLate : ir.IsLate (ir.macGroupGq st)
  gqField : ir.valueField (ir.macGroupGq st) = ir.domainField (st.dom)
  conv : (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).isSome = true
  fit : ∀ fc ∈ (ir.macGrouping st).groups, fc.2 * ir.macConvMaxAt st / 2 <
      (ir.macGrouping st).base ^ (ir.macGrouping st).digitCount
  digitsRoom : ir.digitsRoomB (ir.macGroupGq st) (st.dom) (ir.macGrouping st).base = true
  finalRoom : ir.finalRoomB (ir.macTailParts st).real.quotExpr (st.dom)
      (ir.macGrouping st).groups.length = true

/-- **`GroupedMacFactsC` is decidable**, as the conjunction of its fields. -/
instance (G : Gens) (st : ir.MacSite) :
    Decidable (ir.GroupedMacFactsC G st) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
      ⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩,
     fun ⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
      ⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩⟩

variable (ir) in
/-- **The grouped tail of the MAC of `st` at the generators `G`, as a check**
(`GroupedMacFactsC`). -/
def groupedMacCB (G : Gens) (st : ir.MacSite) : Bool :=
  decide (ir.GroupedMacFactsC G st)

variable (ir) in
/-- **The tail of the MAC of `st` at the generators `G`, as a check**: a grouped tail
(`groupedMacCB`), a one-digit tail (`oneDigitMacCB`) or an ungrouped digit tail (`digitsMacCB`), by
the tail's form. -/
def macTailCB (G : Gens) (st : ir.MacSite) : Bool :=
  if (ir.macTailParts st).real.grouped.isSome then ir.groupedMacCB G st
  else if (ir.macTailParts st).real.isOneDigitTail then ir.oneDigitMacCB G st
  else ir.digitsMacCB G st

variable (ir primeNodes) in
/-- **Predicate `q` plays role `role` in the MAC of site `st`** (`MacFormC.Role`), as a check: the
role fits the form of the site's tail (grouped, one-digit or digit, read off the tail's
realization), and `q` is the site's tail, its H predicate, or a predicate of the role's shape at
the site's parts. -/
def macRoleAtB (S : Structure) (st : ir.MacSite) (role : MacRole) (q : ℕ) : Bool :=
  let R := (ir.macTailParts st).real
  let b := (ir.predicateT q).body
  match role with
  | .tail => q == st.tail
  | .h => st.cross.hPredIsB q
  | .groupRow g => R.grouped.isSome && decide (g < (ir.macGrouping st).groups.length) &&
      ir.groupRowB (ir.srcLeafIvl primeNodes S) (st.dom) (ir.macUnitsAt st)
        (ir.macGrouping st) (ir.macGroupAcc st) g ((ir.macGrouping st).groups.getD g default) b
  | .residues => R.grouped.isSome &&
      match b with
      | .equal d (.mul R₁ R₂) R₃ _ => d == st.dom &&
          R₁.beq (ir.macGrouping st).residues && R₂.beq (ir.macGrouping st).residues &&
          R₃.beq (ir.macGrouping st).residues
      | _ => false
  | .gqLookup => R.grouped.isSome &&
      match b with
      | .mem _ [.leaf g] (.range _) (.lookup _) => g == ir.macGroupGq st
      | _ => false
  | .quotLookup => (R.grouped.isSome || R.isOneDigitTail) &&
      match b with
      | .mem _ [D] (.range _) (.lookup _) => D.beq R.quotExpr
      | _ => false
  | .accRow => !R.grouped.isSome &&
      match b with
      | .equal d Lr (.leaf z) _ => d == st.dom &&
          ir.constAll z 0 (ir.exprLen (ir.macTailParts st).lhs) (ir.domainField (st.dom)) &&
          accTerms (ir.charOf (ir.domainField (st.dom)))
            (if R.isOneDigitTail then ir.macOneAcc st else ir.macDigitsAcc st) Lr
            (ir.macTailParts st).lhs
      | _ => false
  | .lowLookup => !R.grouped.isSome && !R.isOneDigitTail &&
      match b with
      | .mem _ [.leaf l] (.range _) (.lookup _) => l == ir.macLow st
      | _ => false
  | .topLookup => !R.grouped.isSome && !R.isOneDigitTail &&
      match b with
      | .mem _ [D] (.range _) (.lookup _) => D.beq (ir.macTop st)
      | _ => false
  | .wrap => !R.grouped.isSome && !R.isOneDigitTail &&
      match b with
      | .mem _ [D] (.range _) _ => D.beq (ir.macWrapExpr st)
      | _ => false

/-- **The facts of a MAC check over a field of characteristic `2` with its tail, at the
certificate's generators `G`** (`TwoMacC`): a cross-field `equal` with both blinds, the check's
facts at the site's tail (`macTwoFieldAtB`), the tail (`macTailTwoB`); the tag late; the operands
reading no late value; the blind the tag's pad copy; the cross-field `equal` a source predicate. -/
structure TwoMacFactsC (G : Gens) (st : ir.MacSite) : Prop where
  lt : st.pid < ir.predicates.length
  blind : st.cross.hasBlindB = true
  blindX : st.cross.hasBlindXB = true
  sideOk : ir.macTwoFieldAtB primeNodes st.pid (st.dom) (st.op) (st.blind)
    st.cross.mac (st.tail) = true
  tail : ir.macTailTwoB st.pid (st.dom) (st.op) (st.blind)
    st.cross.mac (st.tail) = true
  tagGen : G.at st.cross.mac.tag = .tag st.pid
  tagNotSource : ¬ ir.IsSourceValue st.cross.mac.tag
  tagLate : ir.IsLate st.cross.mac.tag
  xNoLate : ∀ v ∈ ir.exprNodes st.cross.x, ir.noLateReadB v = true
  yNoLate : ∀ v ∈ ir.exprNodes st.cross.y, ir.noLateReadB v = true
  blindCopy : ir.isPadCopyB (st.blind) st.cross.mac.tag .polynomialBits = true
  source : ir.inSource (ir.predicate st.pid) = true
  chars : MacChars ir st.cross.dx st.cross.dy

/-- **`TwoMacFactsC` is decidable**, as the conjunction of its fields. -/
instance (G : Gens) (st : ir.MacSite)
    : Decidable (ir.TwoMacFactsC (primeNodes := primeNodes) G st) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => ⟨h1, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11, h12, h13⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => ⟨h1, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11, h12, h13⟩⟩

variable (ir primeNodes) in
/-- **A MAC check over a field of characteristic `2` with its tail at the generators `G`, as a
check** (`TwoMacFactsC`). -/
def twoMacCB (G : Gens) (st : ir.MacSite) : Bool :=
  decide (ir.TwoMacFactsC (primeNodes := primeNodes) G st)

/-- **The facts of the modular tail `t` of the MAC of site `st`, at the certificate's generators
`G`**: its tail is the modular tail `t`; the cross-field `equal` is a source predicate and its `y`
operand reads within `[0, 1]` by the source values' intervals; the tag is late, of one coordinate,
generated as the tag of the site; the carries are generated as the carries of the site; the
operands read no late value and no range message; the cells are a committed cell of their domain,
the tag is a late value of a domain of the program and no committed cell of it; the carries are
late; the range message after the tag is the quotient, whose modular site is the site's. The
tail's shape (`MacModularCore`) is the record check's, which the
soundness side's structural checks give (`EventsOk`). -/
structure ModularMacFactsC (S : Structure) (G : Gens) (st : ir.MacSite) (t : ModularTail) :
    Prop where
  /-- The site's predicate is a predicate of the program. -/
  lt : st.pid < ir.predicates.length
  /-- The realization's tail is `t`. -/
  tail : st.cross.mac.tail = .modular t
  /-- The cross-field `equal` is a source predicate. -/
  source : ir.inSource (ir.predicateT st.pid) = true
  /-- `y` reads within `[0, 1]` by the source values' intervals. -/
  ivl : IvlWithin (ir.srcIvl (ir.srcLeafIvl primeNodes S) (ir.domainField st.cross.dy)
    st.cross.y) 0 1
  /-- The tag is generated as the tag of the site. -/
  tagGen : G.at st.cross.mac.tag = .tag st.pid
  /-- The tag is no source value. -/
  tagNotSource : ¬ ir.IsSourceValue st.cross.mac.tag
  /-- The tag is late. -/
  tagLate : ir.IsLate st.cross.mac.tag
  /-- The tag has one coordinate. -/
  tag1 : (ir.value st.cross.mac.tag).size = 1
  /-- The carries are generated as the carries of the site. -/
  carryGen : G.at t.carries = .carry st.pid
  /-- The carries are no source value. -/
  carryNotSource : ¬ ir.IsSourceValue t.carries
  /-- The `x` operand reads no late value and no range message. -/
  xNoLate : ∀ v ∈ ir.exprNodes st.cross.x, ir.noLateReadB v = true
  /-- The `y` operand reads no late value and no range message. -/
  yNoLate : ∀ v ∈ ir.exprNodes st.cross.y, ir.noLateReadB v = true
  /-- The cells are a committed cell of their domain. -/
  cellsCell : ir.isCellValue (ir.value t.cells).domain t.cells = true
  /-- The tag's domain is a domain of the program. -/
  tagDomain : (ir.value st.cross.mac.tag).domain < ir.domains.length
  /-- The tag is no committed cell of its domain. -/
  tagNotCell : ir.isCellValue (ir.value st.cross.mac.tag).domain st.cross.mac.tag = false
  /-- The tag is a late value of its domain, so its pad has a cell there. -/
  tagLateOf : ir.isLateOf (ir.value st.cross.mac.tag).domain st.cross.mac.tag = true
  /-- The carries are late. -/
  carryLate : ir.IsLate t.carries
  /-- The range message after the tag is the quotient. -/
  quotAfter : (ir.rangeAfter st.cross.mac.tag).map Fin.val = some t.quotient
  /-- The quotient's modular site is the site's predicate's. -/
  quotSite : (ir.rangeSite? t.quotient).map (·.site.pid) = some st.pid

/-- **`ModularMacFactsC` is decidable**, as the conjunction of its fields. -/
instance (S : Structure) (G : Gens) (st : ir.MacSite) (t : ModularTail) :
    Decidable (ir.ModularMacFactsC (primeNodes := primeNodes) S G st t) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩⟩

variable (ir primeNodes) in
/-- **The modular tail of the MAC of site `st` at the generators `G`, as a check**
(`ModularMacFactsC` at the realization's modular tail; `false` at another tail). -/
def modularMacCB (S : Structure) (G : Gens) (st : ir.MacSite) : Bool :=
  match st.cross.mac.tail with
  | .hosted _ => false
  | .twoTail _ => false
  | .modular t => decide (ir.ModularMacFactsC (primeNodes := primeNodes) S G st t)

variable (ir) in
/-- **Predicate `q` plays role `role` at the modular site `st`**, as a check: the rows of the
tail, the type predicate of the tail's carries (their `typeSource`), or the realization's H
predicate; `false` at another tail. -/
def modularRoleAtB (st : ir.MacSite) (role : ModularRole) (q : ℕ) : Bool :=
  match st.cross.mac.tail with
  | .hosted _ => false
  | .twoTail _ => false
  | .modular t =>
    match role with
    | .rows => q == t.rows
    | .carryBool => decide ((ir.value t.carries).typeSource = .pred q)
    | .h => st.cross.hPredIsB q

variable (ir primeNodes) in
/-- **The facts of a MAC site whose tail has a blind**: the MAC check over a field of
characteristic `2` where the site's domain has it, else the MAC, tail and interval facts. -/
def fieldSiteCB (S : Structure) (G : Gens) (st : ir.MacSite) : Bool :=
  if ir.charOf (ir.domainField (st.dom)) = 2 then ir.twoMacCB primeNodes G st
  else ir.macBaseCB primeNodes S G st && ir.macTailCB G st && ir.macIvlB primeNodes S st

variable (ir primeNodes) in
/-- **A MAC site's facts**, by the tail: the facts of a site whose tail has a blind
(`fieldSiteCB`) at the hosted and the two-tail realizations, the modular tail's facts
(`modularMacCB`) at the modular one; a site of a link fails. -/
def siteCB (S : Structure) (G : Gens) (st : ir.MacSite) : Bool :=
  match st.cross.real with
  | .mac _ =>
    match st.cross.mac.tail with
    | .hosted _ => ir.fieldSiteCB primeNodes S G st
    | .twoTail _ => ir.fieldSiteCB primeNodes S G st
    | .modular _ => ir.modularMacCB primeNodes S G st
  | .link _ => false

end

end GordieHowe.RealizedProgram
