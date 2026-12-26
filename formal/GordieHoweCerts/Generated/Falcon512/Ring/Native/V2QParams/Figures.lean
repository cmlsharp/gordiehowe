-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `612` rounds, `16777827` chain inputs, trees of at most `2981` leaves, `60` queried
leaves, `2008` verifier queries, `2981` positions, `48`-byte
digests, every round error at most `255 / 2^260`, every load passing the Chernoff test
`2^-4070` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 612
  keys := 16777827
  N := 2981
  nq := 60
  kq := 2008
  pos := 2981
  k := 48
  errorMax := 255
  errorExp := 260
  chernoff := 4070
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨612, 16777827, 2981, 60, 2008, 2981, 48, 255, 260, 4070, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.V2QParams
