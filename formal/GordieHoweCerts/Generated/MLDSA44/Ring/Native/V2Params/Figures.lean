-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1288` rounds, `197893` chain inputs, trees of at most `3285` leaves, `64` queried
leaves, `3414` verifier queries, `6501` positions, `32`-byte
digests, every round error at most `122880 / 2^140`, every load passing the Chernoff test
`2^-2800` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Native.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1288
  keys := 197893
  N := 3285
  nq := 64
  kq := 3414
  pos := 6501
  k := 32
  errorMax := 122880
  errorExp := 140
  chernoff := 2800
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1288, 197893, 3285, 64, 3414, 6501, 32, 122880, 140, 2800, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Native.V2Params
