-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `612` rounds, trees of at most `3354` leaves, `63` queried
leaves, `2047` verifier queries, `615` digests per chain input, `3354` positions, `48`-byte
digests, every round error at most `40 / 2^260`, every load passing the Chernoff test
`2^-4070` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 612
  N := 3354
  nq := 63
  kq := 2047
  D := 615
  pos := 3354
  k := 48
  errorMax := 40
  errorExp := 260
  chernoff := 4070
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨612, 3354, 63, 2047, 615, 3354, 48, 40, 260, 4070, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.V2QParams
