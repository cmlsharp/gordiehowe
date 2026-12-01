-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MDL.ECDSA.ROMParams`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `2236` rounds, trees of at most `4069` leaves, `171` queried
leaves, `6698` verifier queries, `4475` digests per chain input, `5436` positions, `32`-byte
digests, every round error at most `68153926 / 2^140`, every load passing the Chernoff test
`2^-2890` at `z = 93 / 92`, no doubled source challenge, every domain's loads passing on the default stream, unsealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MDL.ECDSA.ROMParams

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 2236
  N := 4069
  nq := 171
  kq := 6698
  D := 4475
  pos := 5436
  k := 32
  errorMax := 68153926
  errorExp := 140
  chernoff := 2890
  zNum := 93
  zDen := 92
  doubledSources := false
  defaultLoads := true
  sealing := .unsealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨2236, 4069, 171, 6698, 4475, 5436, 32, 68153926, 140, 2890, 93, 92, false, true, .unsealed⟩ :=
  rfl

end GordieHowe.Generated.MDL.ECDSA.ROMParams
