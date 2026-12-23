-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.RealizationValid

/-!
# The rows' operand of a modular tail, at small programs

A modular cross-field `equal` of two chunks of width `4` (eight coordinates) whose `y` operand has
five coordinates (not a multiple of the width): the operand check (`modularOperandB`, sound for
`ModularOperand`) accepts the zero extension `ZeroExtend(5, 8)(y)` as the exporter writes it
(compiler/program_builder.h: one reindex over `y` concatenated with one zero constant) and refuses
`y` itself, a padding by `y`'s first coordinate, a padding by a constant `1`, a padding by a zero of
another field, and an extension to another length. At an operand of eight coordinates (a multiple of
the width) it accepts `y` itself and refuses the zero extension.
-/

public section

namespace GordieHoweTest.ModularOperand

open GordieHowe GordieHowe.RealizedProgram

/-- **A program with one modular cross site**: `y` (value `0`, of `len` coordinates), the
constant zero (value `1`), the constant one (value `2`), `x` (value `3`), all in domain `0` (field
`0`), and a constant zero of domain `1` (value `4`, field `1`). -/
@[expose] def program (len : ℕ) : RealizedProgram where
  phases := 0
  statement := { checks := [] }
  fields := [{ name := "GF(p)", characteristic := 97, degree := 1 },
    { name := "GF(q)", characteristic := 101, degree := 1 }]
  domains := [
    { name := "A", field := 0, gkr := .twoHand, commitment := .products, opening := .ligero },
    { name := "B", field := 1, gkr := .twoHand, commitment := .products, opening := .ligero }]
  values := [
    { name := "y", domain := 0, shape := [len], kind := .priv, type := .field, role := .source },
    { name := "zero", domain := 0, shape := [1], kind := .constant [0], type := .field,
      role := .source },
    { name := "one", domain := 0, shape := [1], kind := .constant [1], type := .field,
      role := .source },
    { name := "x", domain := 0, shape := [len], kind := .priv, type := .field, role := .source },
    { name := "zeroB", domain := 1, shape := [1], kind := .constant [0], type := .field,
      role := .source }]
  exprs := []
  predicates := []
  tables := []
  challenges := []
  messages := []
  batches := []
  circuits := []
  realizationCircuits := []
  convs := []
  rangeMessages := []
  redraws := []
  sealing := .unsealed

/-- **The modular tail's record** (its fields are not read by the operand check). -/
@[expose] def tail : ModularTail :=
  { accMax := 0, weights := 0, taps := [], cells := 0, quotient := 0, carries := 0, rows := 0 }

/-- **The MAC's realization**: two chunks of width `4` with the modular tail. -/
@[expose] def real : MacRealization where
  macField := 0
  key := 0
  keys := .powers
  tag := 0
  hPredicate := none
  chunks := 2
  width := 4
  tail := .modular tail

/-- **The cross-field `equal`** of `x` and `y` with the MAC `real`. -/
@[expose] def cross : CrossPred where
  dx := 0
  x := .leaf 3
  dy := 0
  y := .leaf 0
  kind := { width := 1 }
  real := .mac real

/-- **The zero extension of `y` to eight coordinates**, padded by value `z`: the map
`0, 1, 2, 3, 4, 5, 5, 5` over `y ++ z`. -/
@[expose] def extended (z : ℕ) : Expr :=
  .reindex [(0, 1, 5), (5, 0, 3)] (.concat (.leaf 0) (.leaf z))

example : IndexMap.toList [(0, 1, 5), (5, 0, 3)] = (IndexMap.zeroExtend 1 5 8).toList := by
  decide +kernel

-- Five coordinates: the zero extension is accepted, every other padding refused.
example : (program 5).modularOperandB cross (extended 1) = true := by decide +kernel
example : (program 5).ModularOperand cross (extended 1) :=
  modularOperandB_iff.1 (by decide +kernel)
example : (program 5).modularOperandB cross (.leaf 0) = false := by decide +kernel
example : (program 5).modularOperandB cross (extended 2) = false := by decide +kernel
-- A zero of another field (`y`'s domain has field `0`, value `4` field `1`) is refused.
example : (program 5).modularOperandB cross (extended 4) = false := by decide +kernel
example : (program 5).modularOperandB cross
    (.reindex [(0, 1, 5), (0, 0, 3)] (.concat (.leaf 0) (.leaf 1))) = false := by decide +kernel
example : (program 5).modularOperandB cross
    (.reindex [(0, 1, 5), (5, 0, 4)] (.concat (.leaf 0) (.leaf 1))) = false := by decide +kernel
example : (program 5).modularOperandB cross
    (.reindex [(0, 1, 5), (5, 0, 3)] (.concat (.leaf 3) (.leaf 1))) = false := by decide +kernel

-- Eight coordinates: the operand itself is accepted, a zero extension refused.
example : (program 8).modularOperandB cross (.leaf 0) = true := by decide +kernel
example : (program 8).ModularOperand cross cross.y := modularOperandB_iff.1 (by decide +kernel)
example : (program 8).modularOperandB cross
    (.reindex [(0, 1, 8)] (.concat (.leaf 0) (.leaf 1))) = false := by decide +kernel

end GordieHoweTest.ModularOperand
