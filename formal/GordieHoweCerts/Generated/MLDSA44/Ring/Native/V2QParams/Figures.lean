-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1288` rounds, trees of at most `4189` leaves, `126` queried
leaves, `4346` verifier queries, `2577` digests per chain input, `8313` positions, `48`-byte
digests, every round error at most `2064467 / 2^260`, every load passing the Chernoff test
`2^-990` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1288
  N := 4189
  nq := 126
  kq := 4346
  D := 2577
  pos := 8313
  k := 48
  errorMax := 2064467
  errorExp := 260
  chernoff := 990
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1288, 4189, 126, 4346, 2577, 8313, 48, 2064467, 260, 990, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams
