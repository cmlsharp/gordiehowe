-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Native.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2269` rounds, trees of at most `4069` leaves, `272` queried
leaves, `8078` verifier queries, `4541` digests per chain input, `7568` positions, `48`-byte
digests, every round error at most `13358901 / 2^260`, every load passing the Chernoff test
`2^-990` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Native.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2269
  N := 4069
  nq := 272
  kq := 8078
  D := 4541
  pos := 7568
  k := 48
  errorMax := 13358901
  errorExp := 260
  chernoff := 990
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2269, 4069, 272, 8078, 4541, 7568, 48, 13358901, 260, 990, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Native.QROMParams
