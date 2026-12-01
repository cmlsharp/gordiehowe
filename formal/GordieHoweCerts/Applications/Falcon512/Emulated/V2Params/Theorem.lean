-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.Frontend.HashFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.Frontend.AlgebraFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.Frontend.Redraw
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.RedrawSource

@[expose] public section

/-!
# GordieHowe: the source program's soundness at `Falcon512.Emulated.V2Params`

The source program of the emulated Falcon-512 proof of possession at the V2 parameters is
sound (`source`, the generic `Emulated.redrawSource`) at the selection's squared error
(`Falcon512.selectEpsSq`): `(717/2^128)²` at `h2p.select.delta`, `0` elsewhere, its redraw
`h2p.select#2.delta` among them. The program draws `h2p.select.delta` again
(`NameFacts.redrawOf_selectDelta`) in field `0` (`NameFacts.selectDelta_field`), and its generated
numerator there is `717`.
-/

namespace GordieHowe.Falcon512.Emulated.V2Params

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.Falcon512.Emulated.V2Params.Program (program)
open Generated.Falcon512.Emulated.V2Params.Names (names selectDelta_val)
open Generated.Falcon512.Emulated.V2Params (interp ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `Falcon512.Emulated.V2Params`**
(`GordieHowe.Generated.Falcon512.Emulated.V2Params.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.Falcon512.Emulated.V2Params.proofSystem

/-- **The source program's soundness of `Falcon512.Emulated.V2Params`** (`Emulated.redrawSource`):
the program draws `h2p.select.delta` again, in field `0`, with generated numerator `717`, and its
honest nodes are `bit`, `GF(2^16)` and `GF(p^1)`. -/
noncomputable def source : Configuration.SourceFront certified VarWitness
    (redrawSourceState program RealizedProgram.gf128 RealizedProgram.gold2) :=
  redrawSource certified
    ⟨_, Generated.Falcon512.Emulated.V2Params.NameFacts.redrawOf_selectDelta⟩
    Generated.Falcon512.Emulated.V2Params.NameFacts.selectDelta_field
    (by
      show 717 ≤ (choices.src names.selectDelta).1
      norm_num [GordieHowe.FigureChoices.src, choices, List.getD_cons_zero, selectDelta_val])
    rfl

instantiate_config GordieHowe.Falcon512.Emulated.V2Params
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.Falcon512.Emulated.V2Params
