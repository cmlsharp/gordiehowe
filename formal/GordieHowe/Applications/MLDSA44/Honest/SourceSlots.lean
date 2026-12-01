-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

@[expose] public section

/-!
# GordieHowe: the fixed witness slots of ML-DSA-44's source roles

A source-role record (`RealizedProgram.SourceRoleEntry`) carries a role tag and a slot; the honest
witness reads the slot as a witness component (`HashSourceValues.meaning`,
`AlgebraSourceValues.meaning`, `SelectionSourceValues.meaning`). The slots here are part of the
role table's format: one constant per witness component, the same in every ML-DSA-44 program, and
the compiler's table uses exactly these values (each application proves its slots against the
checked role table). The only per-program slots are the Keccak rounds' word slots
(`MldsaNRoleSlots.hashRoundSlots`).
-/

namespace GordieHowe.MLDSA44

/-! ## The hash roles' fixed slots -/

namespace HashSlot

/-- The `.hashBit` slot of the message buffer. -/
@[match_pattern] abbrev buffer : Nat := 0

/-- The `.hashBit` slot of the message flags. -/
@[match_pattern] abbrev flags : Nat := 1

/-- The `.hashWord` slot of `w1`'s packed words. -/
@[match_pattern] abbrev w1 : Nat := 0

/-- The `.hashWord` slot of `μ`'s packed words. -/
@[match_pattern] abbrev mu : Nat := 1

/-- `w1`'s word slot precedes `μ`'s. -/
theorem w1_lt_mu : w1 < mu := by decide

end HashSlot

/-! ## The algebra roles' fixed slots (`.aWitness`) -/

namespace AlgebraSlot

/-- The slot of `z`. -/
@[match_pattern] abbrev z : Nat := 0

/-- The slot of the hint. -/
@[match_pattern] abbrev hint : Nat := 1

/-- The slot of the challenge. -/
@[match_pattern] abbrev challenge : Nat := 2

/-- The slot of `w'`. -/
@[match_pattern] abbrev w : Nat := 3

/-- The slot of UseHint's output bits. -/
@[match_pattern] abbrev w1 : Nat := 4

/-- The slot of UseHint's signs. -/
@[match_pattern] abbrev nonpositive : Nat := 5

/-- The slot of UseHint's offset. -/
@[match_pattern] abbrev offset : Nat := 6

/-- The slot of UseHint's slack. -/
@[match_pattern] abbrev slack : Nat := 7

end AlgebraSlot

/-! ## The selection roles' fixed slots (`.selection`) -/

namespace SelectionSlot

/-- The slot of the selected bytes. -/
@[match_pattern] abbrev selected : Nat := 0

/-- The slot of the packed threshold words. -/
@[match_pattern] abbrev threshold : Nat := 1

/-- The slot of the memory's read values. -/
@[match_pattern] abbrev readValue : Nat := 2

/-- The slot of the memory's read origins. -/
@[match_pattern] abbrev readOrigin : Nat := 3

/-- The slot of the memory's encoded cells. -/
@[match_pattern] abbrev encoded : Nat := 4

/-- The slot of the memory's final origins. -/
@[match_pattern] abbrev finalOrigin : Nat := 5

/-- The slot of the memory's unit column. -/
@[match_pattern] abbrev unit : Nat := 6

/-- The slot of the memory's origin column. -/
@[match_pattern] abbrev origin : Nat := 7

end SelectionSlot

end GordieHowe.MLDSA44
