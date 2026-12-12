-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweNative.Language.ExportChecks
import GordieHoweNative.ProofSystem.Zerocheck.LinearTerminal.Charges

/-! # The zerocheck point by coordinates: its moves, its fractions and the reader's checks -/

namespace GordieHowe.Test.CoordinatePoint

open GordieHowe.BatchedZerocheck GordieHowe.BatchedZerocheck.Linear GordieHowe.IOP
  GordieHowe.IOP.PartCharges
open GordieHowe.RealizedProgram (BatchPoint)
open GordieHowe.RealizedProgram.Export

-- The point by coordinates takes `n` moves, the point in one move one.
example : roundsLin 2 3 .coordinates = 15 := rfl
example : roundsLin 2 3 .oneMessage = 13 := rfl
example : roundsLin 2 0 .coordinates = 6 := rfl
example : movesAt (.linear .coordinates) 2 3 = 15 := rfl

-- The point by coordinates charges `1/q` per coordinate; the rest of the batch is unchanged.
example : fracsLin 7 6 2 3 2 .coordinates =
    diag [⟨1, 7⟩, ⟨1, 7⟩, ⟨4, 7⟩, ⟨2, 7⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨1, 7⟩] := rfl
example : fracsLin 7 6 2 3 2 .oneMessage =
    diag [⟨2, 7⟩, ⟨4, 7⟩, ⟨2, 7⟩, ⟨2, 7⟩, ⟨2, 6⟩, ⟨1, 7⟩] := rfl
example : fracsLin 7 6 2 3 0 .coordinates = diag [⟨4, 7⟩, ⟨2, 6⟩, ⟨1, 7⟩] := rfl

-- At degree four the linear terminal sends three middles (two more moves) and charges `4/q`.
example : roundsLin 4 3 .coordinates = 17 := rfl
example : fracsLin 7 6 4 3 1 .oneMessage =
    diag [⟨1, 7⟩, ⟨8, 7⟩, ⟨4, 7⟩, ⟨4, 6⟩, ⟨1, 7⟩] := rfl

/-- A linear terminal of one relation of degree two on two operands, three rounds, skip width 3. -/
private def lt : LinearTerminal where
  operands := 2
  degree := 2
  parts := 1
  padInput := 0
  padStart := 0
  skipPads := 2
  roundPads := 6
  operandPads := 8
  pD := 10
  pTop := 11
  topCells := 1
  bitPads := 0

private def coordChallenge (n : Nat) : Move :=
  .challenge
    { name := "batch.coordinate", kind := .field 1, count := n, elementBytes := 8
      streamBytes := 8 * n }

private def pointChallenge (n : Nat) : Move :=
  .challenge { name := "batch.point", kind := .field n, elementBytes := 8, streamBytes := 8 * n }

/-- A selector-free batch at the linear terminal with its point by coordinates. -/
private def coordBatch : Batch where
  name := "A.boolean"
  operandField := "prime"
  arity := 2
  degree := 2
  instances := 8
  width := 3
  rounds := 3
  pads := 12
  selectorFree := true
  terminal := .linear lt
  point := .coordinates
  transcript := [coordChallenge 3]
  charges := [{ name := "batch.coordinate", count := 3, error := .field 1 0 }]

/-- The same batch with no rounds, so no point. -/
private def coordBatch0 : Batch :=
  { coordBatch with rounds := 0, transcript := [], charges := [] }

/-- A batch at the product terminal with its point in one move. -/
private def productBatch : Batch where
  name := "B.range"
  operandField := "prime"
  arity := 2
  degree := 2
  instances := 8
  width := 3
  rounds := 3
  pads := 12
  transcript := [pointChallenge 3]
  charges := [{ name := "batch.point", error := .field 3 0 }]

-- Accepted: the coordinates under the linear terminal, with rounds and without.
#guard coordBatch.pointValidB
#guard coordBatch.modeledB
#guard coordBatch0.pointValidB
#guard coordBatch0.modeledB
-- Accepted: the point in one move under the linear terminal and under products.
#guard { coordBatch with
    point := .oneMessage
    transcript := [pointChallenge 3]
    charges := [{ name := "batch.point", error := .field 3 0 }] }.pointValidB
#guard productBatch.modeledB
#guard productBatch.pointValidB

-- Refused: the coordinates under the product terminal.
#guard !{ coordBatch with terminal := .products, selectorFree := false }.modeledB
-- Refused: a product-terminal batch charging `batch.coordinate`, or drawing it.
#guard !{ productBatch with charges := productBatch.charges ++
    [({ name := "batch.coordinate", error := .field 1 0 } : RoundCharge)] }.modeledB
#guard !{ productBatch with transcript := productBatch.transcript ++ [coordChallenge 3] }.modeledB
-- Refused: a coordinate batch whose first move or first charge is `batch.point`.
#guard !{ coordBatch with transcript := [pointChallenge 3] }.pointValidB
#guard !{ coordBatch with
    charges := [{ name := "batch.point", error := .field 3 0 }] }.pointValidB
-- Refused: a coordinate batch that also draws or charges `batch.point`.
#guard !{ coordBatch with transcript := [coordChallenge 3, pointChallenge 3] }.pointValidB
#guard !{ coordBatch with charges := coordBatch.charges ++
    [({ name := "batch.point", error := .field 3 0 } : RoundCharge)] }.pointValidB
-- Refused: a one-move batch that also charges `batch.coordinate`.
#guard !{ productBatch with charges := productBatch.charges ++
    [({ name := "batch.coordinate", error := .field 1 0 } : RoundCharge)] }.pointValidB
-- Refused: with no rounds, a `batch.point` charge, or a `batch.coordinate` move.
#guard !{ coordBatch0 with charges := [{ name := "batch.point", error := .field 0 0 }] }.pointValidB
#guard !{ coordBatch0 with transcript := [coordChallenge 0] }.pointValidB
-- Refused: the wrong count or kind of the coordinates.
#guard !{ coordBatch with transcript := [coordChallenge 2] }.pointValidB
#guard !{ coordBatch with
    charges := [{ name := "batch.coordinate", count := 3, error := .field 3 0 }] }.pointValidB

end GordieHowe.Test.CoordinatePoint
