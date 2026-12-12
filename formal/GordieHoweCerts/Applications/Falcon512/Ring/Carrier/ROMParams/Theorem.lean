-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.ROMParams.Certified
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Falcon512.Ring.Honest
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.ROMParams.Facts

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `Falcon512.Ring.Carrier.ROMParams`

The frontend's round-by-round knowledge soundness of `Π_P₀` at the Falcon ring relation
(`GordieHowe.Falcon512.Ring.rbr_carrier`: the relation `GordieHowe.Falcon512.Ring.rel` at the statement's ring and challenge, the
extractor `GordieHowe.Falcon512.Ring.proj`, the errors `511/p^2` at `member.ring.gamma` and `1022/p^2` at
`signature.r`), composed with the
proof system (`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.causal_rbr_knowledge_soundness` at the forked domains of `proofSystem`),
and the proof system's completeness and honest-verifier zero knowledge
(`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.completeness`,
`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.hvzk`), each at the proof system `proofSystem` (`GordieHoweCerts/Applications/Falcon512/Ring/Carrier/ROMParams/Certified.lean`).
-/

namespace GordieHowe.Falcon512.Ring.Carrier.ROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.Falcon512.Ring.Carrier.ROMParams.Program (program)
open Generated.Falcon512.Ring.Carrier.ROMParams (interp ready ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `Falcon512.Ring.Carrier.ROMParams`**
(`GordieHowe.Generated.Falcon512.Ring.Carrier.ROMParams.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates, at the selections' soundness from the program check. -/
abbrev proofSystem : ProofSystems :=
  Generated.Falcon512.Ring.Carrier.ROMParams.proofSystem

/-- **The state function of `Π_P₀`'s round-by-round knowledge soundness** (`RealizedProgram.eventState`)
at the relation, the extractor's projection and the source challenges' event, the frontend's soundness
proofs as its argument. -/
abbrev sourceState :=
  program.eventState interp Ring.rel Ring.proj Ring.carrierEvent Ring.carrierEvent_use Ring.sound_carrier

/-- **Round-by-round knowledge soundness of `Π_P₀` for `Falcon512.Ring.Carrier.ROMParams`** at the ring
relation `Ring.rel`, the extractor `Ring.extractor` and the errors `511/p^2` at
`member.ring.gamma`, `1022/p^2` at `signature.r`, `0` elsewhere. -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound Ring.rel (program.sourceVerifier interp) Ring.extractor
      sourceState
      (program.roundError interp (Ring.carrierEps (program := program) interp)) :=
  Ring.rbr_carrier

/-- **The source challenge's error is within its fraction** (`FigureChoices.src`). -/
theorem carrierEps_le (j : ℕ) (hj : program.IsSourceChal j) :
    Ring.carrierEps (program := program) interp j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  have hc : Fintype.card (interp 0).K = pGold ^ 2 := by convert goldilocksExt2_card <;> rfl
  rcases (FalconRandomPoint.isSourceChal_iff (program := program) j).1 hj with rfl | rfl
  · simp only [Ring.carrierEps, if_pos rfl, Generated.Falcon512.Ring.Carrier.ROMParams.Names.memberRingGamma_val, FigureChoices.src, choices, List.getD_cons_zero,
        List.getD_cons_succ, hc]
    norm_num [pGold]
  · simp only [Ring.carrierEps, Generated.Falcon512.Ring.Carrier.ROMParams.Names.signatureRChal_val, Generated.Falcon512.Ring.Carrier.ROMParams.Names.memberRingGamma_val, one_ne_zero,
        if_false, if_pos rfl, FigureChoices.src, choices,
        List.getD_cons_zero, List.getD_cons_succ, hc]
    norm_num [pGold]

/-- Domain `A`'s node `GF(p^1)` is the prime subfield `F_p`. -/
instance : Ring.PrimeNode (interp 0) :=
  ⟨⟨RelativePacking.fixedField _ pGold 1, fun x => by
    change x ∈ RealizedProgram.gold2Node "GF(p^1)" ↔ _
    rw [RealizedProgram.gold2Node, if_pos rfl]
    rfl⟩⟩

/-- **The source program's soundness of `Falcon512.Ring.Carrier.ROMParams`** (`Configuration.SourceFront`): the frontend's
round-by-round knowledge soundness (`source_rbr_knowledge_soundness`) at the carrier's errors
(`Ring.carrierEps`, within `carrierEps_le`), and the honest nodes' `1` (`Ring.oneNodes`). -/
noncomputable def source :=
  ({ rel := Ring.rel,
     proj := Ring.proj,
     eps := Ring.carrierEps (program := program) interp,
     sound := .of_rbr source_rbr_knowledge_soundness (program.roundError_final interp _),
     eps_le := Configuration.SourceFront.eps_le_of_frac certified rfl carrierEps_le,
     oneNodes := Ring.oneNodes } :
    Configuration.SourceFront certified Native.CoreWit _)

instantiate_config GordieHowe.Falcon512.Ring.Carrier.ROMParams
  from [GordieHowe.Configuration.CertifiedSource] (cp := certified) (src := source) at proofSystem

end GordieHowe.Falcon512.Ring.Carrier.ROMParams
