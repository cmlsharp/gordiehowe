-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `555` rounds, `66090` chain inputs, trees of at most `1792` leaves, `39` queried
leaves, `1581` verifier queries, `1792` positions, `32`-byte
digests, every round error at most `36196353 / 2^140`, every load passing the Chernoff test
`2^-4160` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 555
  keys := 66090
  N := 1792
  nq := 39
  kq := 1581
  pos := 1792
  k := 32
  errorMax := 36196353
  errorExp := 140
  chernoff := 4160
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨555, 66090, 1792, 39, 1581, 1792, 32, 36196353, 140, 4160, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params
