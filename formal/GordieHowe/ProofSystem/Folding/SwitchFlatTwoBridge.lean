-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatView
public import GordieHowe.ProofSystem.Folding.SwitchFlatROM

@[expose] public section

/-!
# Specializing the arbitrary-depth physical stream to two switches

The generic eleven-round-per-switch schedule should coincide with the
literal 23-round flat switch whose algebraic acceptance and full-table
extraction have been checked. This module records the specialization.
-/

namespace GordieHowe.Folding.SwitchFlatTwoBridge

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal

variable {K : Type} [Field K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

def shapes : SwitchFlatSchedule.ShapeChain K state.O.code.k 2 :=
  .cons middle (.cons final .nil)

theorem spec_eq :
    SwitchFlatSchedule.spec state 2 (shapes state middle final) =
      SwitchFlatProtocol.spec state middle final := by
  unfold SwitchFlatSchedule.spec SwitchFlatProtocol.spec
  congr 1
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

end GordieHowe.Folding.SwitchFlatTwoBridge
