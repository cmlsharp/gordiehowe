-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2QParams.Frontend.Redraw
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.MLDSA44.Emulated.HonestFull

@[expose] public section

/-!
# GordieHowe: the source program's soundness at `MLDSA44.Emulated.V2QParams`

The source program of the emulated ML-DSA-44 proof of possession at the quantum-sized V2
parameters is sound (`source`, `Configuration.SourceFront`) at SampleInBall's squared errors
(`sampleEpsSq`):
`(264/2^256)²` at `h2c.sample.select.delta`, `(295/2^256)²` at `h2c.sample.mem.delta`, `0` at their
redraws (`sourceSound`,
`GordieHoweCerts/Applications/MLDSA44/Emulated/V2QParams/Frontend/Redraw.lean`).
The errors are within the generated bounds (`SourceFront.eps_le_of_frac_sq`): at the first draws,
which the program draws again, within the generated fractions' numerators over `2^256`, squared; at
the redraws, `0`.
-/

namespace GordieHowe.MLDSA44.Emulated.V2QParams

open Generated.MLDSA44.Emulated.V2QParams.Names

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.MLDSA44.Emulated.V2QParams.Program (program)
open Generated.MLDSA44.Emulated.V2QParams (interp certified choices)
open scoped NNReal

/-- **The proof system of `MLDSA44.Emulated.V2QParams`**
(`GordieHowe.Generated.MLDSA44.Emulated.V2QParams.proofSystem`): the generic per-field proof system
at the certificates' sources. -/
abbrev proofSystem : Generated.MLDSA44.Emulated.V2QParams.ProofSystems :=
  Generated.MLDSA44.Emulated.V2QParams.proofSystem

/-- **The errors at the source challenges the program does not draw again are within their
fractions**: they are the redraws, whose errors are `0`
(`Emulated.sampleEpsSq_le_of_redrawOf_none`). -/
theorem sampleEpsSq_le_of_none (j : ℕ) (_ : program.IsSourceChal j)
    (hr : program.redrawOf j = none) :
    sampleEpsSq j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 :=
  Emulated.sampleEpsSq_le_of_redrawOf_none
    ⟨_, Generated.MLDSA44.Emulated.V2QParams.NameFacts.redrawOf_sampleSelectDelta⟩
    ⟨_, Generated.MLDSA44.Emulated.V2QParams.NameFacts.redrawOf_sampleMemDelta⟩ hr _

/-- **The errors at the first draws are within their fractions' numerators over `2^256`,
squared**; `0` elsewhere (`Emulated.sampleEpsSq_le_sq`). -/
theorem sampleEpsSq_le_sq (j j' : ℕ) (_ : program.IsSourceChal j)
    (_ : program.redrawOf j = some j') :
    sampleEpsSq j ≤
      (((choices.src j).1 : ℝ≥0) / Fintype.card (interp (program.chalField j)).K) ^ 2 :=
  Emulated.sampleEpsSq_le_sq (F0 := RealizedProgram.gold4)
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDelta_field
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDelta_field
    (num := fun j => (choices.src j).1)
    (by norm_num [GordieHowe.FigureChoices.src, choices, List.getD_cons_zero,
      sampleSelectDelta_val])
    (by norm_num [GordieHowe.FigureChoices.src, choices, List.getD_cons_zero, List.getD_cons_succ,
      sampleMemDelta_val]) j

/-- **The source program's soundness of `MLDSA44.Emulated.V2QParams`**
(`Configuration.SourceFront`): the source program sound at SampleInBall's squared errors
(`sourceSound`), within the generated bounds (`sampleEpsSq_le_of_none`, `sampleEpsSq_le_sq`), and
the honest nodes' `1`. -/
noncomputable def source : Configuration.SourceFront certified MLDSA44.VarWitness sourceState where
  rel := rel
  proj := proj
  eps := sampleEpsSq
  sound := sourceSound
  eps_le := Configuration.SourceFront.eps_le_of_frac_sq certified sampleEpsSq_le_of_none
    sampleEpsSq_le_sq
  oneNodes := Emulated.oneNodes

instantiate_config GordieHowe.MLDSA44.Emulated.V2QParams
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.MLDSA44.Emulated.V2QParams
