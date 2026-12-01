-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Native.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1080` rounds, trees of at most `1506` leaves, `89` queried
leaves, `3233` verifier queries, `1086` digests per chain input, `1506` positions, `32`-byte
digests, every round error at most `3737982985 / 2^140`, every load passing the Chernoff test
`2^-3600` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Native.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1080
  N := 1506
  nq := 89
  kq := 3233
  D := 1086
  pos := 1506
  k := 32
  errorMax := 3737982985
  errorExp := 140
  chernoff := 3600
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1080, 1506, 89, 3233, 1086, 1506, 32, 3737982985, 140, 3600, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Native.ROMParams
