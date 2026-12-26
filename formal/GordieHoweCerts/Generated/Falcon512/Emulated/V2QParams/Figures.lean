-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1233` rounds, `50332878` chain inputs, trees of at most `5063` leaves, `140` queried
leaves, `4433` verifier queries, `9159` positions, `48`-byte
digests, every round error at most `480 / 2^260`, every load passing the Chernoff test
`2^-2650` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Emulated.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1233
  keys := 50332878
  N := 5063
  nq := 140
  kq := 4433
  pos := 9159
  k := 48
  errorMax := 480
  errorExp := 260
  chernoff := 2650
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1233, 50332878, 5063, 140, 4433, 9159, 48, 480, 260, 2650, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Emulated.V2QParams
