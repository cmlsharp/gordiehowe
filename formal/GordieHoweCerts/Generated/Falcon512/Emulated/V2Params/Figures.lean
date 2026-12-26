-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Emulated.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1233` rounds, `16909518` chain inputs, trees of at most `3615` leaves, `76` queried
leaves, `3461` verifier queries, `6687` positions, `32`-byte
digests, every round error at most `122880 / 2^140`, every load passing the Chernoff test
`2^-3730` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Emulated.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1233
  keys := 16909518
  N := 3615
  nq := 76
  kq := 3461
  pos := 6687
  k := 32
  errorMax := 122880
  errorExp := 140
  chernoff := 3730
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1233, 16909518, 3615, 76, 3461, 6687, 32, 122880, 140, 3730, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Emulated.V2Params
