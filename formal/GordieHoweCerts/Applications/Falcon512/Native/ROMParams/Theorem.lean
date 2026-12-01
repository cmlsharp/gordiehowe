-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Native.ROMParams.Certified
public import GordieHowe.Applications.Falcon512.Native.Frontend.Algebra
public import GordieHoweCerts.Applications.Falcon512.Frontend.Hash
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.Frontend.HashFacts
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.Frontend.AlgebraFacts
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.Falcon512.Native.HonestFull

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `Falcon512.Native.ROMParams`

The frontend's round-by-round knowledge soundness of `Π_P₀` at the Falcon-512 proof-of-possession
relation (`GordieHowe.Falcon512.rbr_of_views`: the relation `rel` at the decoded key, the extractor
`proj`, the error `717/2^128` at `h2p.select.delta`) composed with the proof system
(`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.causal_rbr_knowledge_soundness` at the forked domains of `proofSystem`): the proof system's protocol is round-by-round
knowledge sound for `rel` at the proof system's extractor reading `proj`, with the phase errors
(`GordieHowe.RealizedProgram.phaseError`) `717/2^128 + 64/2^128` and `16448/(q^9 − 189)` and the domain proofs' errors.
The frontend's two obligations are proved: the hash view (`falconHashView`,
`GordieHoweCerts/Applications/Falcon512/Frontend/Hash.lean`: the Keccak trace's SHAKE256 call over the nonce and the message at
the length the in-message flags encode) and domain A's algebra (`algebraSound`,
`GordieHowe/Applications/Falcon512/Native/Frontend/Algebra.lean`).

**Round-by-round knowledge soundness of `Π_P₀`** (`source_rbr_knowledge_soundness`): `rbr_of_views falconHashView
algebraSound`, with state function `sourceState` and errors `Program.roundError selectEps`.
-/

namespace GordieHowe.Falcon512.Native.ROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.Falcon512.Native.ROMParams.Program (program)
open Generated.Falcon512.Native.ROMParams (interp ready ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `Falcon512.Native.ROMParams`**
(`GordieHowe.Generated.Falcon512.Native.ROMParams.proofSystem`): the generic per-field proof system
at the certificates' sources, whose circuits enforce their entries and accept the honest inputs by
the certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.Falcon512.Native.ROMParams.proofSystem

/-- **The state function of `Π_P₀`'s round-by-round knowledge soundness** (`RealizedProgram.eventState`)
at the relation, the extractor's projection and the source challenges' event, the frontend's soundness
proofs as its argument. -/
abbrev sourceState :=
  program.eventState interp rel proj selectEvent selectEvent_use (sound_of_views falconHashView (algebraSound normSound))

/-- **Round-by-round knowledge soundness of `Π_P₀` for `Falcon512.Native.ROMParams`** at the relation
`rel`, the extractor `extractor` and the errors `717/2^128` at `h2p.select.delta`, `0` elsewhere
(`rbr_of_views` at the hash view `falconHashView` and domain A's `algebraSound`). -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound rel (program.sourceVerifier interp) extractor
      sourceState
      (program.roundError interp (selectEps (program := program) (FH := RealizedProgram.gf128))) :=
  rbr_of_views falconHashView (algebraSound normSound)

/-- **The source challenges' errors are within their fractions** (`FigureChoices.src`). -/
theorem sampleEps_le (j : ℕ) (_ : program.IsSourceChal j) :
    (selectEps (program := program) (FH := RealizedProgram.gf128)) j ≤
      ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  unfold selectEps
  split_ifs with h0
  · subst h0
    show (717 : ℝ≥0) / 2 ^ 128 ≤ _
    norm_num [FigureChoices.src, choices, List.getD_cons_zero, List.getD_cons_succ,
      Generated.Falcon512.Native.ROMParams.Names.selectDelta_val]
  · exact zero_le'

/-- **The source program's soundness of `Falcon512.Native.ROMParams`** (`Configuration.SourceFront`): the frontend's
round-by-round knowledge soundness (`source_rbr_knowledge_soundness`) at the source challenges'
errors, within their generated fractions (`sampleEps_le`), and the honest nodes' `1`. -/
noncomputable def source : Configuration.SourceFront certified VarWitness
    sourceState where
  rel := rel
  proj := proj
  eps := (selectEps (program := program) (FH := RealizedProgram.gf128))
  sound := .of_rbr source_rbr_knowledge_soundness (program.roundError_final interp _)
  eps_le := Configuration.SourceFront.eps_le_of_frac certified rfl sampleEps_le
  oneNodes := oneNodes (FH := RealizedProgram.gf128) (FA := RealizedProgram.fq9)

instantiate_config GordieHowe.Falcon512.Native.ROMParams
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.Falcon512.Native.ROMParams
