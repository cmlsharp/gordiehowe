-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.QROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2273` rounds, trees of at most `6144` leaves, `342` queried
leaves, `9338` verifier queries, `4549` digests per chain input, `10213` positions, `48`-byte
digests, every round error at most `16329473 / 2^260`, every load passing the Chernoff test
`2^-940` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Carrier.QROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2273
  N := 6144
  nq := 342
  kq := 9338
  D := 4549
  pos := 10213
  k := 48
  errorMax := 16329473
  errorExp := 260
  chernoff := 940
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2273, 6144, 342, 9338, 4549, 10213, 48, 16329473, 260, 940, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Carrier.QROMParams
