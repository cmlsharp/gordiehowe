-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.Common

@[expose] public section

/-!
# GordieHowe: the naming schema of an emulated Falcon-512 program

The objects of an emulated Falcon-512 proof-of-possession program (C++
`lib/gordiehowe/examples/falcon/falcon_emulated.h`) the emulated frontend reads beyond the common
schema (`FalconHNames`): domain `A`'s integer algebra (`magnitudes.*`, `norm.sum`, `norm.bound`,
`encoding.low2`, `encoding.budget`, `encoding.high2`) and the digits of its bounded values.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The names of domain `A`'s integer algebra** (`FalconENames`'s component). -/
structure FalconEAlgebraNames where
  /-- `key.coefficients`. -/
  keyCoefficients : ValueId
  /-- `magnitudes.mag1`. -/
  magnitudesMag1 : ValueId
  /-- `magnitudes.mag2`. -/
  magnitudesMag2 : ValueId
  /-- `encoding.low2`. -/
  encodingLow2 : ValueId
  /-- `encoding.budget.offset`. -/
  encodingBudgetOffset : ValueId
  /-- `norm.squares`. -/
  normSquares : ValueId
  /-- `[range.magnitudes.mag1.d*]`. -/
  mag1Digits : List ValueId
  /-- `[range.norm.bound.d*]`. -/
  normBoundDigits : List ValueId
  /-- `magnitudes.shift`. -/
  magnitudesShift : ConstId
  /-- `magnitudes.zero`. -/
  magnitudesZero : ConstId
  /-- `norm.sum.zero`. -/
  normSumZero : ConstId
  /-- `magnitudes.s1`. -/
  magnitudesS1 : PredId
  /-- `magnitudes.s2`. -/
  magnitudesS2 : PredId
  /-- `norm.sum`. -/
  normSum : PredId
  /-- The range predicate of `magnitudes.mag1`. -/
  magnitudesMag1Range : PredId
  /-- The range predicate of `magnitudes.mag2`. -/
  magnitudesMag2Range : PredId
  /-- The range predicate of `encoding.low2`. -/
  encodingLow2Range : PredId
  /-- `encoding.budget`. -/
  encodingBudget : PredId
  /-- `norm.bound`. -/
  normBound : PredId
  /-- `encoding.high2`. -/
  encodingHigh2 : PredId
  /-- `[crossing.c_A, s2, signature.s1, magnitudes.mag2, encoding.low2,
  range.magnitudes.mag1.d*, range.norm.bound.d*]`. -/
  aValues : List ValueId
  /-- The digit base of `magnitudes.mag1`'s bound expression. -/
  mag1Base : Nat
  /-- The digit base of `norm.squares`'s bound expression. -/
  normSquaresBase : Nat

/-- **The naming schema of an emulated Falcon-512 program**: the common schema and domain `A`'s
integer algebra. -/
class FalconENames (program : RealizedProgram) extends FalconHNames program, FalconEAlgebraNames

/-- **The names of the selection's second draw**: the objects of an emulated program that draws
`h2p.select.delta` twice (the V2 profile), each the copy at the redraw of a first-draw object; a
program with one draw has none of them. -/
class FalconESecondDrawNames (program : RealizedProgram) extends FalconENames program where
  /-- `h2p.select#2.route`, the selection's route at the redraw. -/
  selectRouteCopy : PredId
  /-- `h2p.select#2.delta`, the redraw of `selectDelta`. -/
  selectDeltaCopy : ChalId
  /-- The value `h2p.select#2.delta`. -/
  selectDeltaCopyValue : ValueId

end GordieHowe.Falcon512
