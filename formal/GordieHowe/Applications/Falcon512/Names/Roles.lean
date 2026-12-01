-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Applications.Falcon512.Honest.SourceSlots

@[expose] public section

/-!
# GordieHowe: the source-role slots of a Falcon-512 program

The per-program slots of the generated source-role table: the word slots of the Keccak rounds of
`h2p.shake`, a grid of eleven permutations (the absorb, then the ten squeezes) of `24` rounds. The
other slots are fixed (`GordieHowe/Applications/Falcon512/Honest/SourceSlots.lean`).
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The source-role slots of a Falcon-512 program**: the word slots of the Keccak rounds, row `p`
the permutation (the absorb, then the ten squeezes), entry `t` the round. -/
class FalconRoleSlots (program : RealizedProgram) where
  /-- The word slot of round `t` of permutation `p` (the rounds' `*.value.words`). -/
  hashRoundSlots : IdGrid .roleSlot

/-- **The rounds' word slots are a grid of `11` permutations of `24` rounds**, its rows apart, above
the squeezed state's word slot (`HashSlot.state`). -/
class FalconRoleSlotsFacts (program : RealizedProgram) [R : FalconRoleSlots program] : Prop where
  /-- Eleven rows, one per permutation. -/
  rows : R.hashRoundSlots.rows = 11
  /-- Twenty-four entries per row, one per round. -/
  count : R.hashRoundSlots.count = 24
  /-- The entries of a row are apart. -/
  stride_pos : 0 < R.hashRoundSlots.stride
  /-- The rows do not overlap. -/
  row_le : R.hashRoundSlots.stride * R.hashRoundSlots.count ≤ R.hashRoundSlots.rowStride
  /-- The rounds' slots lie above the squeezed state's. -/
  state_lt_base : HashSlot.state < (R.hashRoundSlots.base : Nat)

namespace FalconRoleSlotsFacts

variable {program : RealizedProgram} [R : FalconRoleSlots program] [FalconRoleSlotsFacts program]

/-- **Round `t` of permutation `p` owns its slot.** -/
theorem owner?_get (p : Fin 11) (t : Fin 24) :
    R.hashRoundSlots.owner? (R.hashRoundSlots.get p t) = some ((p : Nat), (t : Nat)) :=
  IdGrid.owner?_get (stride_pos (program := program)) (row_le (program := program))
    (by rw [rows (program := program)]; exact p.isLt)
    (by rw [count (program := program)]; exact t.isLt)

/-- **A round's slot is not the squeezed state's.** -/
theorem get_ne_state (p t : Nat) : (R.hashRoundSlots.get p t : Nat) ≠ HashSlot.state := by
  have := state_lt_base (program := program)
  rw [IdGrid.get_val]
  omega

end FalconRoleSlotsFacts

end GordieHowe.Falcon512
