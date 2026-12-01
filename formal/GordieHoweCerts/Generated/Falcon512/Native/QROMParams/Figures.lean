-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Native.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2315` rounds, trees of at most `4069` leaves, `255` queried
leaves, `7951` verifier queries, `4635` digests per chain input, `7327` positions, `48`-byte
digests, every round error at most `13358901 / 2^260`, every load passing the Chernoff test
`2^-1870` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Native.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2315
  N := 4069
  nq := 255
  kq := 7951
  D := 4635
  pos := 7327
  k := 48
  errorMax := 13358901
  errorExp := 260
  chernoff := 1870
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2315, 4069, 255, 7951, 4635, 7327, 48, 13358901, 260, 1870, 65, 64, false, false, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Native.QROMParams
