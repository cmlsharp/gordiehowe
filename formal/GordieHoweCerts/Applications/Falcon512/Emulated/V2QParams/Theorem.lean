-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.HashFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.AlgebraFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.Redraw
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.RedrawSource

@[expose] public section

/-!
# GordieHowe: the source program's soundness at `Falcon512.Emulated.V2QParams`

The source program of the emulated Falcon-512 proof of possession at the quantum-sized V2
parameters is sound (`source`, the generic `Emulated.redrawSource`) at the selection's squared
error (`Falcon512.selectEpsSq`): `(717/2^256)²` at `h2p.select.delta`, `0` elsewhere, its redraw
`h2p.select#2.delta` among them. The program draws `h2p.select.delta` again
(`NameFacts.redrawOf_selectDelta`) in field `0` (`NameFacts.selectDelta_field`), and its generated
numerator there is `717`.
-/

namespace GordieHowe.Falcon512.Emulated.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.Falcon512.Emulated.V2QParams.Program (program)
open Generated.Falcon512.Emulated.V2QParams.Names (names selectDelta_val)
open Generated.Falcon512.Emulated.V2QParams (interp ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `Falcon512.Emulated.V2QParams`**
(`GordieHowe.Generated.Falcon512.Emulated.V2QParams.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.Falcon512.Emulated.V2QParams.proofSystem

/-- **The source program's soundness of `Falcon512.Emulated.V2QParams`** (`Emulated.redrawSource`):
the program draws `h2p.select.delta` again, in field `0`, with generated numerator `717`, and its
honest nodes are `bit`, `GF(2^16)` and `GF(p^1)`. -/
noncomputable def source : Configuration.SourceFront certified VarWitness
    (redrawSourceState program RealizedProgram.gf256 RealizedProgram.gold4) :=
  redrawSource certified
    ⟨_, Generated.Falcon512.Emulated.V2QParams.NameFacts.redrawOf_selectDelta⟩
    Generated.Falcon512.Emulated.V2QParams.NameFacts.selectDelta_field
    (by
      show 717 ≤ (choices.src names.selectDelta).1
      norm_num [GordieHowe.FigureChoices.src, choices, List.getD_cons_zero, selectDelta_val])
    rfl

instantiate_config GordieHowe.Falcon512.Emulated.V2QParams
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.Falcon512.Emulated.V2QParams
