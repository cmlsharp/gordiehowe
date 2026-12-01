-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Native.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2269` rounds, trees of at most `3392` leaves, `137` queried
leaves, `6323` verifier queries, `4541` digests per chain input, `6155` positions, `32`-byte
digests, every round error at most `69439724 / 2^140`, every load passing the Chernoff test
`2^-2800` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Native.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2269
  N := 3392
  nq := 137
  kq := 6323
  D := 4541
  pos := 6155
  k := 32
  errorMax := 69439724
  errorExp := 140
  chernoff := 2800
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2269, 3392, 137, 6323, 4541, 6155, 32, 69439724, 140, 2800, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Native.ROMParams
