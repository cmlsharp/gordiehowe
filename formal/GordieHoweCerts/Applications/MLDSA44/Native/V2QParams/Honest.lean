-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Honest.SampleInBall
public import GordieHoweCerts.Applications.MLDSA44.Native.V2QParams.HonestWordFacts
public import GordieHoweCerts.Applications.MLDSA44.Native.V2QParams.Frontend.Redraw

@[expose] public section

/-!
# GordieHowe: the honest facts of domain `H` of `MLDSA44.Native.V2QParams`

The program facts of domain `H`'s honest values at the native ML-DSA-44 program at the V2
parameters, from its generated names and checked facts: the honest hash's (`MldsaHHonest`),
SampleInBall's honest cells (`MldsaHSelHonest`) and the second draw's bodies (`MldsaHCopies`, by
`MldsaHSecondDraw.toCopies`).
-/

namespace GordieHowe.MLDSA44.Native.V2QParams

open Generated.MLDSA44.Native.V2QParams Program

/-- The native program at the quantum-sized V2 parameters has the honest hash's facts. -/
instance : MldsaHHonest program where
  words_checks := HonestWordFacts.wordsChecks
  muOut_view := HonestWordFacts.muOut_view
  w1_view := HonestWordFacts.w1_view
  msg_cells := HonestWordFacts.msg_cells
  hashInputs_ne := Names.hashInputs_ne
  wordsOwner_checks := Names.wordsOwner_checks

/-- The native program at the quantum-sized V2 parameters has SampleInBall's honest cells. -/
instance : MldsaHSelHonest program where
  sel_cells := HonestWordFacts.sel_cells
  mem_cells := HonestWordFacts.mem_cells
  memCells_ne := Names.memCells_ne
  selCells_ne := Names.selCells_ne
  cells_notHash := Names.cells_notHash
  hPreds_toList := Names.hPreds_toList
  hWordCells_eq := Names.hWordCells_eq
  hBitCells_eq := Names.hBitCells_eq
  memCells_eq := Names.memCells_eq

/-- The native program at the quantum-sized V2 parameters has the second draw's bodies. -/
instance : MldsaHCopies program := MldsaHSecondDraw.toCopies Names.secondDrawPreds_eq

end GordieHowe.MLDSA44.Native.V2QParams
