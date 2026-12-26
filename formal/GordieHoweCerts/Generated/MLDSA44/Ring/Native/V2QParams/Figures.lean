-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1302` rounds, `50332947` chain inputs, trees of at most `4736` leaves, `124` queried
leaves, `4346` verifier queries, `8925` positions, `48`-byte
digests, every round error at most `480 / 2^260`, every load passing the Chernoff test
`2^-990` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1302
  keys := 50332947
  N := 4736
  nq := 124
  kq := 4346
  pos := 8925
  k := 48
  errorMax := 480
  errorExp := 260
  chernoff := 990
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1302, 50332947, 4736, 124, 4346, 8925, 48, 480, 260, 990, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams
