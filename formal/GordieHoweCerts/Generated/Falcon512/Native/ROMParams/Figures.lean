-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Native.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2357` rounds, trees of at most `3604` leaves, `153` queried
leaves, `6711` verifier queries, `4721` digests per chain input, `5298` positions, `32`-byte
digests, every round error at most `3586440187 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Native.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2357
  N := 3604
  nq := 153
  kq := 6711
  D := 4721
  pos := 5298
  k := 32
  errorMax := 3586440187
  errorExp := 140
  chernoff := 2780
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2357, 3604, 153, 6711, 4721, 5298, 32, 3586440187, 140, 2780, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Native.ROMParams
