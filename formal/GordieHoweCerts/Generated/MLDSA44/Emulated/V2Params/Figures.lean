-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData

@[expose] public section

/-!
# The figures of `GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params`

Printed by `scripts/print_figures.sh` from the program's data and its figure choices
(`GordieHowe.ProgramData.figuresComputed`); do not edit.

The figures (`figures`): at most `1350` rounds, `16909635` chain inputs, trees of at most `3710` leaves, `76` queried
leaves, `3694` verifier queries, `6782` positions, `32`-byte
digests, every round error at most `126369 / 2^140`, every load passing the Chernoff test
`2^-2780` at `z = 65 / 64`, not every domain's loads passing on the default stream, sealed. The check of the figures is
`GordieHowe.ProgramData.FiguresOk`.
-/

namespace GordieHowe.Generated.MLDSA44.Emulated.V2Params

open RealizedProgram

/-- **The figures of the program.** -/
def figures : ProgramFigures where
  rounds := 1350
  keys := 16909635
  N := 3710
  nq := 76
  kq := 3694
  pos := 6782
  k := 32
  errorMax := 126369
  errorExp := 140
  chernoff := 2780
  zNum := 65
  zDen := 64
  defaultLoads := false
  sealing := .sealed

/-- **The figures as numerals**, for the statements that evaluate them. -/
theorem figures_eq : figures = ⟨1350, 16909635, 3710, 76, 3694, 6782, 32, 126369, 140, 2780, 65, 64, false, .sealed⟩ :=
  rfl

end GordieHowe.Generated.MLDSA44.Emulated.V2Params
