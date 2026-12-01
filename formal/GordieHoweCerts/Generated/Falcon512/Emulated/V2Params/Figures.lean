-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Emulated.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1233` rounds, trees of at most `3710` leaves, `81` queried
leaves, `3526` verifier queries, `2468` digests per chain input, `6782` positions, `32`-byte
digests, every round error at most `122880 / 2^140`, every load passing the Chernoff test
`2^-3730` at `z = 65 / 64`, some doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Emulated.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1233
  N := 3710
  nq := 81
  kq := 3526
  D := 2468
  pos := 6782
  k := 32
  errorMax := 122880
  errorExp := 140
  chernoff := 3730
  zNum := 65
  zDen := 64
  doubledSources := true
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1233, 3710, 81, 3526, 2468, 6782, 32, 122880, 140, 3730, 65, 64, true, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Emulated.V2Params
