-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `658` rounds, `16843408` chain inputs, trees of at most `1456` leaves, `40` queried
leaves, `1802` verifier queries, `1456` positions, `32`-byte
digests, every round error at most `1962425 / 2^140`, every load passing the Chernoff test
`2^-3600` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 658
  keys := 16843408
  N := 1456
  nq := 40
  kq := 1802
  pos := 1456
  k := 32
  errorMax := 1962425
  errorExp := 140
  chernoff := 3600
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨658, 16843408, 1456, 40, 1802, 1456, 32, 1962425, 140, 3600, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.V2Params
