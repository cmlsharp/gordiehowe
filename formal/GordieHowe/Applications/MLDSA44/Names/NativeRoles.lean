-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Applications.MLDSA44.Honest.SourceSlots

public section

/-!
# GordieHowe: the source-role slots of a native ML-DSA-44 program

A native program with a generated source-role table (`SourceRoles.lean` beside the program) gives
each committed source value a role and a slot; the honest witness reads the slot as a witness
component. The slots of the Keccak rounds' words are a grid (`IdGrid .roleSlot`, row = permutation,
entry = round), found by the compiler at the rounds' word values and emitted with the program's
names (`GordieHowe.MLDSA44.MldsaNNames`).
-/

namespace GordieHowe.MLDSA44

open RealizedProgram

/-- **The source-role slots of a native ML-DSA-44 program**: the word slots of the Keccak rounds,
row `p` the permutation (`μ`'s, `c̃'`'s seven, SampleInBall's two), entry `t` the round. Emitted
for the programs that have a source-role table. -/
class MldsaNRoleSlots (program : RealizedProgram) where
  /-- The word slot of round `t` of permutation `p` (the rounds' `*.value.words`). -/
  hashRoundSlots : IdGrid .roleSlot

/-- **The rounds' word slots are a grid of `10` permutations of `24` rounds**, its rows apart, after
the fixed word slots (`HashSlot.w1`, `HashSlot.mu`). Emitted with the slots (family regularity). -/
class MldsaNRoleSlotsFacts (program : RealizedProgram) [R : MldsaNRoleSlots program] : Prop where
  /-- Ten rows, one per permutation. -/
  rows : R.hashRoundSlots.rows = 10
  /-- Twenty-four entries per row, one per round. -/
  count : R.hashRoundSlots.count = 24
  /-- The entries of a row are apart. -/
  stride_pos : 0 < R.hashRoundSlots.stride
  /-- The rows do not overlap. -/
  row_le : R.hashRoundSlots.stride * R.hashRoundSlots.count ≤ R.hashRoundSlots.rowStride
  /-- The rounds' slots follow `w1`'s and `mu`'s. -/
  mu_lt_base : HashSlot.mu < (R.hashRoundSlots.base : Nat)

namespace MldsaNRoleSlotsFacts

variable {program : RealizedProgram} [R : MldsaNRoleSlots program] [MldsaNRoleSlotsFacts program]

/-- **Round `t` of permutation `p` owns its slot.** -/
theorem owner?_get (p : Fin 10) (t : Fin 24) :
    R.hashRoundSlots.owner? (R.hashRoundSlots.get p t) = some ((p : Nat), (t : Nat)) :=
  IdGrid.owner?_get (stride_pos (program := program)) (row_le (program := program))
    (by rw [rows (program := program)]; exact p.isLt)
        (by rw [count (program := program)]; exact t.isLt)

/-- **A round's slot follows `mu`'s.** -/
theorem mu_lt_get (p t : Nat) : HashSlot.mu < (R.hashRoundSlots.get p t : Nat) := by
  have := mu_lt_base (program := program)
  rw [IdGrid.get_val]
  omega

/-- **A round's slot is not `w1`'s.** -/
theorem get_ne_w1 (p t : Nat) : (R.hashRoundSlots.get p t : Nat) ≠ HashSlot.w1 := by
  have := mu_lt_get (program := program) p t
  have := HashSlot.w1_lt_mu
  omega

/-- **A round's slot is not `mu`'s.** -/
theorem get_ne_mu (p t : Nat) : (R.hashRoundSlots.get p t : Nat) ≠ HashSlot.mu :=
  Nat.ne_of_gt (mu_lt_get (program := program) p t)

end MldsaNRoleSlotsFacts

end GordieHowe.MLDSA44
