-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2092` rounds, trees of at most `4069` leaves, `329` queried
leaves, `8466` verifier queries, `4188` digests per chain input, `7141` positions, `48`-byte
digests, every round error at most `16484193 / 2^260`, every load passing the Chernoff test
`2^-2650` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Emulated.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2092
  N := 4069
  nq := 329
  kq := 8466
  D := 4188
  pos := 7141
  k := 48
  errorMax := 16484193
  errorExp := 260
  chernoff := 2650
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2092, 4069, 329, 8466, 4188, 7141, 48, 16484193, 260, 2650, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Emulated.QROMParams
