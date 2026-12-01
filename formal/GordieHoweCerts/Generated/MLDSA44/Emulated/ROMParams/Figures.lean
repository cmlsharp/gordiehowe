-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Emulated.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2333` rounds, trees of at most `3392` leaves, `159` queried
leaves, `6737` verifier queries, `4669` digests per chain input, `5952` positions, `32`-byte
digests, every round error at most `63455233 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Emulated.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2333
  N := 3392
  nq := 159
  kq := 6737
  D := 4669
  pos := 5952
  k := 32
  errorMax := 63455233
  errorExp := 140
  chernoff := 2780
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2333, 3392, 159, 6737, 4669, 5952, 32, 63455233, 140, 2780, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Emulated.ROMParams
