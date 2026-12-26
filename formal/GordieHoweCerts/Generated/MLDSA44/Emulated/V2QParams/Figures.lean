-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1350` rounds, `50332995` chain inputs, trees of at most `4766` leaves, `140` queried
leaves, `4666` verifier queries, `8862` positions, `48`-byte
digests, every round error at most `480 / 2^260`, every load passing the Chernoff test
`2^-940` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Emulated.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1350
  keys := 50332995
  N := 4766
  nq := 140
  kq := 4666
  pos := 8862
  k := 48
  errorMax := 480
  errorExp := 260
  chernoff := 940
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1350, 50332995, 4766, 140, 4666, 8862, 48, 480, 260, 940, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Emulated.V2QParams
