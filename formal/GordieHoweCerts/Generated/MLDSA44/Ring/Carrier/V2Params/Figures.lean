-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1320` rounds, trees of at most `3285` leaves, `75` queried
leaves, `3621` verifier queries, `2641` digests per chain input, `6357` positions, `32`-byte
digests, every round error at most `94121985 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1320
  N := 3285
  nq := 75
  kq := 3621
  D := 2641
  pos := 6357
  k := 32
  errorMax := 94121985
  errorExp := 140
  chernoff := 2780
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1320, 3285, 75, 3621, 2641, 6357, 32, 94121985, 140, 2780, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params
