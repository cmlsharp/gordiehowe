-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Native.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2209` rounds, trees of at most `3499` leaves, `137` queried
leaves, `6203` verifier queries, `4421` digests per chain input, `6692` positions, `32`-byte
digests, every round error at most `91940078 / 2^140`, every load passing the Chernoff test
`2^-2800` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Native.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2209
  N := 3499
  nq := 137
  kq := 6203
  D := 4421
  pos := 6692
  k := 32
  errorMax := 91940078
  errorExp := 140
  chernoff := 2800
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2209, 3499, 137, 6203, 4421, 6692, 32, 91940078, 140, 2800, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Native.ROMParams
