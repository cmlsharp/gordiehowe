-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.Falcon512.Ring.Carrier.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `955` rounds, trees of at most `2560` leaves, `96` queried
leaves, `3160` verifier queries, `958` digests per chain input, `2560` positions, `32`-byte
digests, every round error at most `43660620 / 2^140`, every load passing the Chernoff test
`2^-4160` at `z = 65 / 64`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.Falcon512.Ring.Carrier.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 955
  N := 2560
  nq := 96
  kq := 3160
  D := 958
  pos := 2560
  k := 32
  errorMax := 43660620
  errorExp := 140
  chernoff := 4160
  zNum := 65
  zDen := 64
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨955, 2560, 96, 3160, 958, 2560, 32, 43660620, 140, 4160, 65, 64, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.Falcon512.Ring.Carrier.ROMParams
