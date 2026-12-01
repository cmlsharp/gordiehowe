-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Emulated.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2092` rounds, trees of at most `3604` leaves, `159` queried
leaves, `6256` verifier queries, `4188` digests per chain input, `6164` positions, `32`-byte
digests, every round error at most `43660620 / 2^140`, every load passing the Chernoff test
`2^-3730` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Emulated.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2092
  N := 3604
  nq := 159
  kq := 6256
  D := 4188
  pos := 6164
  k := 32
  errorMax := 43660620
  errorExp := 140
  chernoff := 3730
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2092, 3604, 159, 6256, 4188, 6164, 32, 43660620, 140, 3730, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Emulated.ROMParams
