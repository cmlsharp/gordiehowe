-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericSchedule

open GordieHowe.Folding.AggregateNativeSHAGenericSchedule

def main : IO UInt32 := do
  if leafFinalFeedCheck then
    IO.println "checked final signed H leaf SHA feed-to-output permutation"
    return 0
  IO.eprintln "signed H leaf SHA output differs from last feed state"
  return 1
