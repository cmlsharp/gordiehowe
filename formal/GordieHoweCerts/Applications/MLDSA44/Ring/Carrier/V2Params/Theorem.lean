-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.Certified
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2Params.Frontend.Front
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.HonestFull
public import GordieHoweCerts.Applications.MLDSA44.Honest.SampleInBall
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.NameFacts

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `MLDSA44.Ring.Carrier.V2Params`

The frontend's round-by-round knowledge soundness of `Π_P₀` at the ML-DSA-44 ring carrier relation
(`GordieHowe.MLDSA44.Ring.Carrier.V2Params.source_rbr_knowledge_soundness`: the relation
`GordieHowe.MLDSA44.Ring.Carrier.rel` at every checked ring statement whose rows the statement
holds, the extractor `GordieHowe.MLDSA44.Ring.Carrier.extractor`, the errors `sourceEps`:
`5143/|Goldilocks^2|` at `member.table.gamma`, `2040/|Goldilocks^2|` at `signature.r`,
SampleInBall's `264/2^128` and `295/2^128` at the ring's images of the native challenges), composed
with the proof system
(`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.causal_rbr_knowledge_soundness` at the forked
domains of `proofSystem`) in `iop_rbr_knowledge_soundness`. Circuit enforcement follows from the
generated certificates.
-/

namespace GordieHowe.MLDSA44.Ring.Carrier.V2Params

open RealizedProgram RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.MLDSA44.Ring.Carrier.V2Params.Program (program)
open Generated.MLDSA44.Ring.Carrier.V2Params (interp ready ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `MLDSA44.Ring.Carrier.V2Params`**
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates, at the selections' soundness from the program check. -/
abbrev proofSystem : ProofSystems :=
  Generated.MLDSA44.Ring.Carrier.V2Params.proofSystem

/-- **The round errors of `Π_P₀`'s challenges** (`Carrier.ringEps` at SampleInBall's view
`MLDSA44.sampleView`): `5143/|Goldilocks^2|` at `member.table.gamma`, `2040/|Goldilocks^2|` at
`signature.r`, `264/2^128` and `295/2^128` at the ring's images of the native challenges. -/
noncomputable abbrev sourceEps : ℕ → ℝ≥0 :=
  Carrier.ringEps (program := program) (F0 := RealizedProgram.gold2) (FH := RealizedProgram.gf128)
    MLDSA44.sampleView

/-- **The source challenges' errors are within their fractions** (`FigureChoices.src`). -/
theorem sourceEps_le (j : ℕ) (hj : program.IsSourceChal j) :
    sourceEps j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  have hc : Fintype.card (interp 0).K = pGold ^ 2 := by convert goldilocksExt2_card <;> rfl
  rcases MldsaCarrierFront.chalCases j hj with rfl | rfl | ⟨j, rfl⟩
  · change ((5143 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K ≤ _
    rw [hc]
    simp only [FigureChoices.src, choices,
      Generated.MLDSA44.Ring.Carrier.V2Params.Names.memberTableGamma_val, List.getD_cons_zero,
      List.getD_cons_succ, ↓reduceIte]
    norm_num [pGold]
  · change ((2040 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K ≤ _
    rw [hc]
    simp only [FigureChoices.src, choices,
      Generated.MLDSA44.Ring.Carrier.V2Params.Names.signatureRChal_val, List.getD_cons_zero,
      List.getD_cons_succ, ↓reduceIte]
    norm_num [pGold]
  · have hn := (MldsaCarrierFront.chalIff j).1 hj
    replace hn : nat.IsSourceChal j := hn
    rw [Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.NameFacts.isSourceChal_iff] at hn
    simp only [Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.sourceChallenges_val, List.map_cons,
      List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · change MLDSA44.sampleEpsOf Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleSelectDelta
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleMemDelta 128
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleSelectDelta ≤ _
      norm_num [MLDSA44.sampleEpsOf,
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.sampleSelectDelta_val,
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.sampleMemDelta_val,
        Generated.MLDSA44.Ring.Carrier.V2Params.Names.nativeChallenges_val, FigureChoices.src,
        choices,
        List.getD_cons_zero, List.getD_cons_succ]
    · change MLDSA44.sampleEpsOf Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleSelectDelta
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleMemDelta 128
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.names.sampleMemDelta ≤ _
      norm_num [MLDSA44.sampleEpsOf,
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.sampleSelectDelta_val,
        Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Names.sampleMemDelta_val,
        Generated.MLDSA44.Ring.Carrier.V2Params.Names.nativeChallenges_val, FigureChoices.src,
        choices,
        List.getD_cons_zero, List.getD_cons_succ]

/-- **The source program's soundness of `MLDSA44.Ring.Carrier.V2Params`** (`Configuration.SourceFront`): the frontend's
round-by-round knowledge soundness (`source_rbr_knowledge_soundness`) at the source challenges'
errors (`sourceEps`, within `sourceEps_le`), and the honest nodes' `1`. -/
noncomputable def source :=
  ({ rel := Carrier.rel (program := program) (F0 := RealizedProgram.gold2) (FH := RealizedProgram.gf128),
     proj := proj,
     eps := sourceEps,
     sound := .of_rbr source_rbr_knowledge_soundness (program.roundError_final interp sourceEps),
     eps_le := Configuration.SourceFront.eps_le_of_frac certified rfl sourceEps_le,
     oneNodes := Carrier.oneNodes } :
    Configuration.SourceFront certified Native.RingW _)

instantiate_config GordieHowe.MLDSA44.Ring.Carrier.V2Params
  from [GordieHowe.Configuration.CertifiedSource] renaming forkLowering → ringLowering
  (cp := certified) (src := source) at proofSystem

end GordieHowe.MLDSA44.Ring.Carrier.V2Params
