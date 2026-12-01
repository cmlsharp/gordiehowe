-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1038` rounds, trees of at most `3258` leaves, `127` queried
leaves, `3730` verifier queries, `1042` digests per chain input, `3258` positions, `48`-byte
digests, every round error at most `12734825 / 2^260`, every load passing the Chernoff test
`2^-4260` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1038
  N := 3258
  nq := 127
  kq := 3730
  D := 1042
  pos := 3258
  k := 48
  errorMax := 12734825
  errorExp := 260
  chernoff := 4260
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1038, 3258, 127, 3730, 1042, 3258, 48, 12734825, 260, 4260, 65, 64, false, false, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.QROMParams
