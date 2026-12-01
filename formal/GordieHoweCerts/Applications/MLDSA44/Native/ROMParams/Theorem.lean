-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.Frontend.Algebra
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Sample
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Hash
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.HonestFull

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `MLDSA44.Native.ROMParams`

The frontend's round-by-round knowledge soundness of `Π_P₀` at the ML-DSA-44 proof-of-possession
relation (`GordieHowe.MLDSA44.rbr_of_views`: the relation `rel` at every key whose preprocessing the
statement holds, the extractor `proj`) at its four obligations, all proved: the hash view
(`hashView`, the Keccak trace's three SHAKE256 calls), SampleInBall's view (`sampleView`: its events
and errors `264/2^128` at `h2c.sample.select.delta` and `295/2^128` at `h2c.sample.mem.delta`, and
its soundness), the crossing (`crossSound`, `mac.equal`) and domain `A`'s algebra (`algebraSound`);
composed with the proof system (`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.causal_rbr_knowledge_soundness` at the forked domains of `ROMParams.proofSystem`) in
`iop_rbr_knowledge_soundness`, at the proof system `proofSystem` of the certificates (no
compiler-trust hypothesis).
-/

namespace GordieHowe.MLDSA44.Native.ROMParams

open Generated.MLDSA44.Native.ROMParams.Names

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.MLDSA44.Native.ROMParams.Program (program)
open Generated.MLDSA44.Native.ROMParams (interp ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `MLDSA44.Native.ROMParams`**
(`GordieHowe.Generated.MLDSA44.Native.ROMParams.proofSystem`): the generic per-field proof system at
the certificates' sources, whose circuits enforce their entries and accept the honest inputs by the
certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.MLDSA44.Native.ROMParams.proofSystem

/-- **The round errors of SampleInBall's challenges** over `GF(2^128)` (`MLDSA44.sampleEpsOf 128`
at the program's challenges `sampleSelectDelta`, `sampleMemDelta`). -/
noncomputable def sampleEps (j : ℕ) : ℝ≥0 :=
  MLDSA44.sampleEpsOf names.sampleSelectDelta names.sampleMemDelta 128 j

/-- **The state function of `Π_P₀`'s round-by-round knowledge soundness** (`RealizedProgram.eventState`)
at the relation, the extractor's projection and the source challenges' event, the frontend's soundness
proofs as its argument. -/
abbrev sourceState :=
  program.eventState interp rel proj sampleEvent sampleEvent_use (sound_of_views hashView sampleView crossSound algebraSound)

/-- **Round-by-round knowledge soundness of `Π_P₀` for `MLDSA44.Native.ROMParams`** at the relation
`rel`, the extractor `extractor` and SampleInBall's errors (`rbr_of_views` at `hashView`,
`sampleView`, `crossSound` and `algebraSound`). -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound rel (program.sourceVerifier interp) extractor
      sourceState
      (program.roundError interp sampleEps) :=
  rbr_of_views hashView sampleView crossSound algebraSound

/-- **The source challenges' errors are within their fractions** (`FigureChoices.src`):
`264/2^128` and `295/2^128` at SampleInBall's challenges. -/
theorem sampleEps_le (j : ℕ) (_ : program.IsSourceChal j) :
    sampleEps j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  unfold sampleEps MLDSA44.sampleEpsOf
  split_ifs <;> subst_vars <;> norm_num [FigureChoices.src, choices, List.getD_cons_zero,
      List.getD_cons_succ, sampleSelectDelta_val, sampleMemDelta_val]

/-- **The source program's soundness of `MLDSA44.Native.ROMParams`** (`Configuration.SourceFront`):
the frontend's round-by-round knowledge soundness (`source_rbr_knowledge_soundness`) at
SampleInBall's errors (`sampleEps`, within `sampleEps_le`), and the honest nodes' `1`
(`MLDSA44.Native.oneNodes`). -/
noncomputable def source : Configuration.SourceFront certified VarWitness
    sourceState where
  rel := rel
  proj := proj
  eps := sampleEps
  sound := .of_rbr source_rbr_knowledge_soundness (program.roundError_final interp sampleEps)
  eps_le := Configuration.SourceFront.eps_le_of_frac certified rfl sampleEps_le
  oneNodes := Native.oneNodes

instantiate_config GordieHowe.MLDSA44.Native.ROMParams
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.MLDSA44.Native.ROMParams
