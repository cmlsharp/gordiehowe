-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

@[expose] public section

/-!
# GordieHowe: the fixed witness slots of Falcon-512's source roles

A source-role record (`RealizedProgram.SourceRoleEntry`) carries a role tag and a slot; the honest
witness reads the slot as a witness component (`HashSourceValues.meaning` and the algebra's and
selection's readers). The slots here are part of the role table's format: one constant per witness
component, the same in every Falcon-512 proof-of-possession program, and the compiler's table uses
exactly these values (each program proves its slots against the checked role table). The only
per-program slots are the Keccak rounds' word slots (`FalconRoleSlots.hashRoundSlots`).
-/

namespace GordieHowe.Falcon512

/-! ## The hash roles' fixed slots -/

namespace HashSlot

/-- The `.hashBit` slot of the nonce. -/
@[match_pattern] abbrev nonce : Nat := 0

/-- The `.hashBit` slot of the message buffer. -/
@[match_pattern] abbrev message : Nat := 1

/-- The `.hashBit` slot of the in-message flags. -/
@[match_pattern] abbrev flags : Nat := 2

/-- The `.hashWord` slot of the squeezed state's words; every round's slot lies above it. -/
@[match_pattern] abbrev state : Nat := 0

end HashSlot

/-! ## The selection roles' fixed slots (`.selection`) -/

namespace SelectionSlot

/-- The slot of the selected words. -/
@[match_pattern] abbrev raw : Nat := 0

/-- The slot of the counter. -/
@[match_pattern] abbrev count : Nat := 1

/-- The slot of the completion flags. -/
@[match_pattern] abbrev full : Nat := 2

end SelectionSlot

/-! ## The statement roles' fixed slots -/

namespace StmtSlot

/-- The slot of `statement.hhat`. -/
@[match_pattern] abbrev hhat : Nat := 0

/-- The slot of the emulated programs' `key.coefficients`. -/
@[match_pattern] abbrev keyCoefficients : Nat := 1

end StmtSlot

/-! ## The algebra roles' fixed slots (`.aWitness`) of the native programs -/

namespace Native.AlgebraSlot

/-- The slot of `crossing.c_A`. -/
@[match_pattern] abbrev cA : Nat := 0

/-- The slot of `s2`. -/
@[match_pattern] abbrev s2 : Nat := 1

/-- The slot of `signature.s1`. -/
@[match_pattern] abbrev s1 : Nat := 2

/-- The slot of `norm.a`. -/
@[match_pattern] abbrev a : Nat := 3

/-- The slot of `norm.sq`. -/
@[match_pattern] abbrev sq : Nat := 4

/-- The slot of `norm.cc`. -/
@[match_pattern] abbrev cc : Nat := 5

/-- The slot of `norm.nd`. -/
@[match_pattern] abbrev nd : Nat := 6

/-- The slot of `norm.nc`. -/
@[match_pattern] abbrev nc : Nat := 7

/-- The slot of `norm.D`. -/
@[match_pattern] abbrev D : Nat := 8

/-- The slot of `norm.Dc`. -/
@[match_pattern] abbrev Dc : Nat := 9

end Native.AlgebraSlot

/-! ## The algebra roles' fixed slots (`.aWitness`) of the emulated programs -/

namespace Emulated.AlgebraSlot

/-- The slot of `crossing.c_A`. -/
@[match_pattern] abbrev cA : Nat := 0

/-- The slot of `s2`. -/
@[match_pattern] abbrev s2 : Nat := 1

/-- The slot of `signature.s1`. -/
@[match_pattern] abbrev s1 : Nat := 2

/-- The slot of `magnitudes.mag1`. -/
@[match_pattern] abbrev mag1 : Nat := 3

/-- The slot of `magnitudes.mag2`. -/
@[match_pattern] abbrev mag2 : Nat := 4

/-- The slot of `encoding.low2`. -/
@[match_pattern] abbrev low2 : Nat := 5

/-- The slot of `norm.squares`. -/
@[match_pattern] abbrev squares : Nat := 6

end Emulated.AlgebraSlot

end GordieHowe.Falcon512
