-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1350` rounds, trees of at most `4189` leaves, `146` queried
leaves, `4750` verifier queries, `2701` digests per chain input, `8285` positions, `48`-byte
digests, every round error at most `480 / 2^260`, every load passing the Chernoff test
`2^-940` at `z = 65 / 64`, some doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Emulated.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1350
  N := 4189
  nq := 146
  kq := 4750
  D := 2701
  pos := 8285
  k := 48
  errorMax := 480
  errorExp := 260
  chernoff := 940
  zNum := 65
  zDen := 64
  doubledSources := true
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1350, 4189, 146, 4750, 2701, 8285, 48, 480, 260, 940, 65, 64, true, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Emulated.V2QParams
