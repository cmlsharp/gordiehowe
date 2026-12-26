-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1320` rounds, `132390` chain inputs, trees of at most `3092` leaves, `70` queried
leaves, `3556` verifier queries, `6164` positions, `32`-byte
digests, every round error at most `94121985 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1320
  keys := 132390
  N := 3092
  nq := 70
  kq := 3556
  pos := 6164
  k := 32
  errorMax := 94121985
  errorExp := 140
  chernoff := 2780
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1320, 132390, 3092, 70, 3556, 6164, 32, 94121985, 140, 2780, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params
