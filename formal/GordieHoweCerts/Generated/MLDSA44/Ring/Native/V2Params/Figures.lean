-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1316` rounds, trees of at most `3492` leaves, `68` queried
leaves, `3522` verifier queries, `2633` digests per chain input, `6351` positions, `32`-byte
digests, every round error at most `122880 / 2^140`, every load passing the Chernoff test
`2^-2800` at `z = 65 / 64`, some doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Ring.Native.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1316
  N := 3492
  nq := 68
  kq := 3522
  D := 2633
  pos := 6351
  k := 32
  errorMax := 122880
  errorExp := 140
  chernoff := 2800
  zNum := 65
  zDen := 64
  doubledSources := true
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1316, 3492, 68, 3522, 2633, 6351, 32, 122880, 140, 2800, 65, 64, true, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Ring.Native.V2Params
