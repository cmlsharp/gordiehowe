-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `555` rounds, trees of at most `2304` leaves, `74` queried
leaves, `2075` verifier queries, `557` digests per chain input, `2304` positions, `48`-byte
digests, every round error at most `141393 / 2^260`, every load passing the Chernoff test
`2^-3700` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 555
  N := 2304
  nq := 74
  kq := 2075
  D := 557
  pos := 2304
  k := 48
  errorMax := 141393
  errorExp := 260
  chernoff := 3700
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨555, 2304, 74, 2075, 557, 2304, 48, 141393, 260, 3700, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams
