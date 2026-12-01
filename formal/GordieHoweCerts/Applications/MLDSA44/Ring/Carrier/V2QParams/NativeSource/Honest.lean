-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Honest.SampleInBall
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.HonestWordFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Frontend.Shape

@[expose] public section

/-!
# GordieHowe: the honest facts of domain `H` of the native source of `MLDSA44.Ring.Carrier.V2QParams`

The program facts of domain `H`'s honest values at the native ML-DSA-44 program at the V2
parameters, from its generated names and checked facts: the honest hash's (`MldsaHHonest`),
SampleInBall's honest cells (`MldsaHSelHonest`).
-/

namespace GordieHowe.MLDSA44.Native.V2QCarrierSource

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource Program

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has the honest hash's facts. -/
instance : MldsaHHonest program where
  words_checks := HonestWordFacts.wordsChecks
  muOut_view := HonestWordFacts.muOut_view
  w1_view := HonestWordFacts.w1_view
  msg_cells := HonestWordFacts.msg_cells
  hashInputs_ne := Names.hashInputs_ne
  wordsOwner_checks := Names.wordsOwner_checks

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has SampleInBall's honest cells. -/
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

end GordieHowe.MLDSA44.Native.V2QCarrierSource
