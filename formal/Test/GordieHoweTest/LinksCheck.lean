-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.Language.RealizedProgram.Links
import GordieHoweCerts.Generated.MDL.ECDSA.V2Params.Program
import GordieHoweCerts.Generated.MDL.ECDSA.V2Params.FieldTable

/-!
# Tests of the link check on the ECDSA mDL

The V2 mDL's exported program has one link in the exponent (predicate `1589`, `link.equal`,
between `H = GF(2^128)` and `A = F_p256`). The link check (`RealizedProgram.linksB`, at the field
table's keys) accepts it, and refuses one-field edits: the quotient bits off by one, `exact`
flipped, an order certificate whose factors do not multiply to `2^128 - 1`, a generator of order a
proper divisor of `2^128 - 1` (`x^3`, of order `(2^128 - 1) / 3`), a predicate reading the mask
`R`, the mask's bits `R_H` of type Field, the one-time pad `O` with one coordinate fewer, and a
second link. Each is decided by the kernel.
-/

namespace GordieHoweTest.LinksCheck

open GordieHowe GordieHowe.RealizedProgram
open GordieHowe.Generated.MDL.ECDSA.V2Params

-- The statements below read the sealed program's predicates and values.
attribute [local semireducible] Program.program

/-- The program. -/
abbrev ir : RealizedProgram := Program.program

/-- The field table's keys. -/
abbrev key : ℕ → FieldKey := fieldTable.interp.key

/-- The link's predicate. -/
abbrev linkPred : ℕ := 1589

/-- The program with the link's realization edited by `f`. -/
def tamperL (f : LinkRealization → LinkRealization) : RealizedProgram :=
  { ir with
    predicates := ir.predicates.modify linkPred fun q =>
      match q.body with
      | .cross c =>
        match c.real with
        | .link L => { q with body := .cross { c with real := .link (f L) } }
        | .mac _ => q
      | _ => q }

/-- The program with value `v` edited by `f`. -/
def tamperV (v : ℕ) (f : Value → Value) : RealizedProgram :=
  { ir with values := ir.values.modify v f }

/-- The program with predicates `qs` appended. -/
def withPreds (qs : List Predicate) : RealizedProgram :=
  { ir with predicates := ir.predicates ++ qs }

/-- The exported program has one link, at predicate `1589`. -/
example : ir.linkSites.map (·.1) = [linkPred] := by decide +kernel

/-- **The exported link passes.** -/
example : ir.linksB key = true := by decide +kernel

/-- The quotient bits off by one: refused (the shape is not `Link.shapeOf`'s). -/
example : (tamperL fun L => { L with shape := { L.shape with qbits := L.shape.qbits + 1 } }).linksB
    key = false := by decide +kernel

/-- `exact` flipped: refused. -/
example : (tamperL fun L => { L with shape := { L.shape with exact := !L.shape.exact } }).linksB
    key = false := by decide +kernel

/-- An order certificate missing its last factor (the product is not `2^128 - 1`): refused. -/
example : (tamperL fun L =>
    { L with orderCert := { L.orderCert with factors := L.orderCert.factors.dropLast } }).linksB
    key = false := by decide +kernel

/-- The generator `x^3` (code `8`), of order `(2^128 - 1) / 3`: refused. -/
example : (tamperL fun L => { L with generator := 8 }).linksB key = false := by decide +kernel

/-- A predicate of `A` reading the mask `R` (value `497`). -/
def readsMask : Predicate where
  name := "reads.mask"
  body := PredBody.equal 1 (Expr.leaf 497) (Expr.leaf 497) (Target.gkr 1)
  reads := []
  degree := []
  role := PredRole.source

/-- A predicate reading the mask `R`: refused. -/
example : (withPreds [readsMask]).linksB key = false := by decide +kernel

/-- The mask's bits `R_H` of type Field: refused. -/
example : (tamperV 498 fun v => { v with type := .field }).linksB key = false := by decide +kernel

/-- The one-time pad `O` with one coordinate fewer: refused. -/
example : (tamperV 499 fun v => { v with shape := [19] }).linksB key = false := by decide +kernel

/-- A second link: refused. -/
example : (withPreds [ir.predicate linkPred]).linksB key = false := by decide +kernel

/-- The linked values `X_A`: the link's `y` operand's leaves. -/
def xa : List ℕ :=
  match (ir.predicate linkPred).body with
  | .cross c => c.y.plainLeaves?.getD []
  | _ => []

/-- `X_A` given the mask's packing-tree node (a cell): refused. -/
example : (tamperV (xa.headD 0) fun v => { v with node := (ir.value 497).node }).linksB key =
    false := by decide +kernel

/-- `A`'s field of degree `2` (the shape is `exact = false` with `d = 2`, not `Link.shapeOf`'s):
refused. -/
example : ({ ir with fields := ir.fields.modify (ir.domainField 1) fun f =>
    { f with degree := 2 } }).linksB key = false := by decide +kernel

end GordieHoweTest.LinksCheck
