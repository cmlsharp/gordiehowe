-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.Language.RealizedProgram.Placement
import GordieHowe.Language.Completeness.Roles

/-!
# Tests of the cells and roles checks at a modular MAC tail's cells and rows

A program of four values in one domain with the objects a modular MAC tail adds to the realized
program: the tail's cells, a node-typed pad copy of a late value (`padCopy _ .modularBits`), and the
tail's rows, an affine `equal` reading the cells, the late value and the quotient's range message
(`rangeMessage`). On it:

* the placement check (`placementE`) accepts the records, so the cells checks hold
  (`cellsValid_of_placementB`): the rows are rows on cells (`rowValueOk` at the range message) and
  the cells' type follows from their node (`typeAtCellB` at the pad copy);
* the honest roles' check (`honestRolesB`) accepts the program: the cells are not a source value, so
  `typedClassB` does not ask for a committed value;
* the same cells declared a source value are refused by the roles' check (`typedClassB`), and the
  cells typed at another node are refused by the types sweep (`types`).
-/

namespace GordieHoweTest.ModularTailChecks

open GordieHowe GordieHowe.RealizedProgram GordieHowe.Twin

/-- The reason a twin reports, if any. -/
def reasonOf : Except StructFailure Unit → Option StructReason
  | .ok _ => none
  | .error f => some f.reason

/-- The tail's rows: the committed value equals the late value plus the cells plus the quotient's
range message. -/
def rows : Predicate :=
  { name := "mac.A", body := .equal 0 (.leaf 0) (.add (.add (.leaf 2) (.leaf 1)) (.leaf 3)) .affine,
    reads := [.late 2, .pad 2, .range 0], degree := [], role := .realization 1 }

/-- A source predicate the rows realize. -/
def source : Predicate :=
  { name := "x", body := .equal 0 (.leaf 0) (.leaf 0) .affine, reads := [], degree := [],
    role := .source }

/-- The program, with the tail's cells (value `1`) declared a value of role `role` at the node
`node`. -/
def program (role : ValueRole) (node : String) : RealizedProgram :=
  { phases := 1,
    statement := { checks := [] },
    fields := [{ name := "Goldilocks^2", characteristic := 18446744069414584321, degree := 2 }],
    domains := [
      { name := "A", field := 0, gkr := .twoHand, commitment := .products, opening := .ligero }],
    values := [
      ({ name := "x", domain := 0, shape := [4], kind := .priv, type := .sub "GF(p^1)",
         node := some { name := "GF(p^1)" }, typeSource := .node, role := .source }),
      ({ name := "mac.cells", domain := 0, shape := [4], kind := .padCopy 2 .modularBits,
         type := .sub "GF(p^1)", node := some { name := node }, typeSource := .node,
         role := role }),
      ({ name := "mac.value", domain := 0, shape := [4], kind := .late, type := .field,
         phase := 1, reads := [], realization := .pad .full, role := .realization 1 }),
      ({ name := "msg(mac.quotient)", domain := 0, shape := [4], kind := .rangeMessage 0,
         type := .field, phase := 1, role := .realization 1 })],
    exprs := [],
    predicates := [rows, source],
    tables := [],
    challenges := [],
    messages := [
      { value := 2, domain := 0, phase := 1, size := 4, space := .full,
        subfieldMessage := false, realization := .pad .full, pad := "pad2" }],
    batches := [],
    circuits := [],
    realizationCircuits := [],
    convs := [],
    rangeMessages := [
      { name := "mac.quotient", phase := 1, size := 4, half := 3, after := 2,
        reads := [.pad 2] }],
    redraws := [],
    sealing := .unsealed }

/-- The program with the cells a realization value at their node. -/
abbrev ir : RealizedProgram := program (.realization 1) "GF(p^1)"

/-- The records: both predicates routed as rows on cells. -/
def S : Structure :=
  { (default : Structure) with routes := [(0, .affine false), (1, .affine false)] }

/-- The rows read the range message as a constant of the cells. -/
example : ir.rowValueOk 3 = true := by decide +kernel

/-- The rows are rows on cells. -/
example : ir.isRow 0 0 = true := by decide +kernel

/-- The cells' type follows from their node. -/
example : ir.typeOwnB 1 = true := by decide +kernel

/-- The records pass the placement check. -/
example : reasonOf (ir.placementE S) = none := by decide +kernel

/-- The cells checks hold. -/
theorem cellsValid : ir.CellsValid := cellsValid_of_placementB (S := S) (by decide +kernel)

/-- The honest roles' check passes. -/
example : ir.honestRolesB [] S = true := by decide +kernel

/-- The honest roles hold. -/
theorem honestRoles : ir.HonestRoles [] S := honestRoles_of_B (by decide +kernel)

/-- The cells declared a source value: refused by the roles' check, as no committed value. -/
example : (program .source "GF(p^1)").typedClassB 1 = false := by decide +kernel

/-- The cells declared a source value: the honest roles' check fails. -/
example : (program .source "GF(p^1)").honestRolesB [] S = false := by decide +kernel

/-- The cells typed at another node: refused by the types sweep, at the cells. -/
example : reasonOf (program (.realization 1) "GF(2^16)").typesE = some .types := by decide +kernel

/-- The cells typed at another node: their type does not follow from their cells. -/
example : (program (.realization 1) "GF(2^16)").typeOwnB 1 = false := by decide +kernel

end GordieHoweTest.ModularTailChecks
