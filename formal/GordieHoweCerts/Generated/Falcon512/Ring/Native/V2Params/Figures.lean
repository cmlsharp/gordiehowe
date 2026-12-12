-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `658` rounds, trees of at most `1638` leaves, `39` queried
leaves, `1790` verifier queries, `663` digests per chain input, `1638` positions, `32`-byte
digests, every round error at most `3737982985 / 2^140`, every load passing the Chernoff test
`2^-3600` at `z = 65 / 64`, no doubled source challenge, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 658
  N := 1638
  nq := 39
  kq := 1790
  D := 663
  pos := 1638
  k := 32
  errorMax := 3737982985
  errorExp := 140
  chernoff := 3600
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨658, 1638, 39, 1790, 663, 1638, 32, 3737982985, 140, 3600, 65, 64, false, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.V2Params
