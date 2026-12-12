-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `555` rounds, trees of at most `1536` leaves, `45` queried
leaves, `1653` verifier queries, `557` digests per chain input, `1536` positions, `32`-byte
digests, every round error at most `36196353 / 2^140`, every load passing the Chernoff test
`2^-4160` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 555
  N := 1536
  nq := 45
  kq := 1653
  D := 557
  pos := 1536
  k := 32
  errorMax := 36196353
  errorExp := 140
  chernoff := 4160
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨555, 1536, 45, 1653, 557, 1536, 32, 36196353, 140, 4160, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params
