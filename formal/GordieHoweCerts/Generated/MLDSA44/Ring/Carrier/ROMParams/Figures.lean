-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2273` rounds, trees of at most `3193` leaves, `159` queried
leaves, `6617` verifier queries, `4549` digests per chain input, `5753` positions, `32`-byte
digests, every round error at most `63455233 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Carrier.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2273
  N := 3193
  nq := 159
  kq := 6617
  D := 4549
  pos := 5753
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
theorem figures_eq : figures = ⟨2273, 3193, 159, 6617, 4549, 5753, 32, 63455233, 140, 2780, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Carrier.ROMParams
