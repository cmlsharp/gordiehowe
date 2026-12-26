-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1320` rounds, `33555750` chain inputs, trees of at most `4096` leaves, `137` queried
leaves, `4564` verifier queries, `8005` positions, `48`-byte
digests, every round error at most `402417 / 2^260`, every load passing the Chernoff test
`2^-940` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1320
  keys := 33555750
  N := 4096
  nq := 137
  kq := 4564
  pos := 8005
  k := 48
  errorMax := 402417
  errorExp := 260
  chernoff := 940
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1320, 33555750, 4096, 137, 4564, 8005, 48, 402417, 260, 940, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams
