-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatHonestAcceptance
public import GordieHowe.ProofSystem.Folding.AggregationHonestField

@[expose] public section

/-!
# Complete honest flat family for the field aggregation branch

The prover supplies a fixed encoded root and then responds online at every
stage of the pinned shared-tree schedule. The physical sparse verifier accepts
for every verifier challenge whenever the original claim vector holds on the
given message.
-/

namespace GordieHowe.Folding.SwitchFlatHonestFamily

open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

noncomputable def flatFamily : AggregationHonestField.FlatFamily K where
  family s d sh M := SwitchFlatHonest.family s d sh M
  root s d sh M c := SwitchFlatHonest.family_root s d sh M c
  accept s d sh M pos claims c :=
    SwitchFlatHonestAcceptance.physical_accepts s d sh M c pos claims

end GordieHowe.Folding.SwitchFlatHonestFamily
