-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `955` rounds, trees of at most `3072` leaves, `201` queried
leaves, `4525` verifier queries, `958` digests per chain input, `3072` positions, `48`-byte
digests, every round error at most `16484193 / 2^260`, every load passing the Chernoff test
`2^-3700` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Carrier.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 955
  N := 3072
  nq := 201
  kq := 4525
  D := 958
  pos := 3072
  k := 48
  errorMax := 16484193
  errorExp := 260
  chernoff := 3700
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨955, 3072, 201, 4525, 958, 3072, 48, 16484193, 260, 3700, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Carrier.QROMParams
