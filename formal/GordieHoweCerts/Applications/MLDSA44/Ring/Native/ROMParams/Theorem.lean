-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.ROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.ROMParams.Frontend.Front
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.HonestFull
public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.NameFacts

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `MLDSA44.Ring.Native.ROMParams`

The frontend's round-by-round knowledge soundness of `Π_P₀` at the native ML-DSA-44 ring relation
(`GordieHowe.MLDSA44.Ring.Native.ROMParams.source_rbr_knowledge_soundness`: the relation
`GordieHowe.MLDSA44.Ring.Native.rel` at every checked ring statement whose rows the statement holds,
the extractor `GordieHowe.MLDSA44.Ring.Native.extractor`, the errors `sourceEps`: `5143/|F_q^6|` at
`member.table.gamma`, SampleInBall's `264/2^128` and `295/2^128` at the ring's images of the native
challenges), composed with the proof system
(`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.causal_rbr_knowledge_soundness` at the forked
domains of `proofSystem`) in `iop_rbr_knowledge_soundness`. Circuit enforcement follows from the
generated certificates.
-/

namespace GordieHowe.MLDSA44.Ring.Native.ROMParams

open RealizedProgram RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.MLDSA44.Ring.Native.ROMParams.Program (program)
open Generated.MLDSA44.Ring.Native.ROMParams (interp ready ProofSystems certified choices)
open scoped NNReal

/-- **The proof system of `MLDSA44.Ring.Native.ROMParams`**
(`GordieHowe.Generated.MLDSA44.Ring.Native.ROMParams.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.MLDSA44.Ring.Native.ROMParams.proofSystem

/-- **The round errors of `Π_P₀`'s challenges** (`Native.ringEps` at SampleInBall's view
`MLDSA44.sampleView`): `5143/|F_q^6|` at `member.table.gamma`, `264/2^128` and `295/2^128` at the
ring's images of the native challenges. -/
noncomputable abbrev sourceEps : ℕ → ℝ≥0 :=
  Native.ringEps (program := program) (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128)
    MLDSA44.sampleView

/-- **The nodes of the program contain `1`.** -/
theorem oneNodes : OneNodes interp Generated.MLDSA44.Ring.Native.ROMParams.Honest.nodes := by
  intro p hp
  exact MLDSA44.Native.oneNodes (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128) p
    (by simp only [Generated.MLDSA44.Ring.Native.ROMParams.Honest.nodes, List.mem_cons,
      List.not_mem_nil, or_false] at hp ⊢; tauto)

/-- **The source challenges' errors are within their fractions** (`FigureChoices.src`). -/
theorem sourceEps_le (j : ℕ) (hj : program.IsSourceChal j) :
    sourceEps j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  have hc : Fintype.card (interp 0).K = 8380417 ^ 6 := by convert mldsaNativeField_card <;> rfl
  rcases MldsaRingFront.chalCases j hj with rfl | rfl | ⟨j, rfl⟩
  · change ((5143 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K ≤ _
    rw [hc]
    simp only [FigureChoices.src, choices,
      Generated.MLDSA44.Ring.Native.ROMParams.Names.memberTableGamma_val, List.getD_cons_zero,
      List.getD_cons_succ, ↓reduceIte]
    norm_num [pGold]
  · change ((2040 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K ≤ _
    rw [hc]
    simp only [FigureChoices.src, choices,
      Generated.MLDSA44.Ring.Native.ROMParams.Names.signatureRChal_val, List.getD_cons_zero,
      List.getD_cons_succ, ↓reduceIte]
    norm_num
  · have hn := (MldsaRingFront.chalIff j).1 hj
    replace hn : nat.IsSourceChal j := hn
    rw [Generated.MLDSA44.Native.ROMParams.NameFacts.isSourceChal_iff] at hn
    simp only [Generated.MLDSA44.Native.ROMParams.Names.sourceChallenges_val, List.map_cons,
      List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · change MLDSA44.sampleEpsOf Generated.MLDSA44.Native.ROMParams.Names.names.sampleSelectDelta
        Generated.MLDSA44.Native.ROMParams.Names.names.sampleMemDelta 128
        Generated.MLDSA44.Native.ROMParams.Names.names.sampleSelectDelta ≤ _
      norm_num [MLDSA44.sampleEpsOf, Generated.MLDSA44.Native.ROMParams.Names.sampleSelectDelta_val,
        Generated.MLDSA44.Native.ROMParams.Names.sampleMemDelta_val,
        Generated.MLDSA44.Ring.Native.ROMParams.Names.nativeChallenges_val, FigureChoices.src,
        choices,
        List.getD_cons_zero, List.getD_cons_succ]
    · change MLDSA44.sampleEpsOf Generated.MLDSA44.Native.ROMParams.Names.names.sampleSelectDelta
        Generated.MLDSA44.Native.ROMParams.Names.names.sampleMemDelta 128
        Generated.MLDSA44.Native.ROMParams.Names.names.sampleMemDelta ≤ _
      norm_num [MLDSA44.sampleEpsOf, Generated.MLDSA44.Native.ROMParams.Names.sampleSelectDelta_val,
        Generated.MLDSA44.Native.ROMParams.Names.sampleMemDelta_val,
        Generated.MLDSA44.Ring.Native.ROMParams.Names.nativeChallenges_val, FigureChoices.src,
        choices,
        List.getD_cons_zero, List.getD_cons_succ]

/-- **The source program's soundness of `MLDSA44.Ring.Native.ROMParams`** (`Configuration.SourceFront`): the frontend's
round-by-round knowledge soundness (`source_rbr_knowledge_soundness`) at the source challenges'
errors (`sourceEps`, within `sourceEps_le`), and the honest nodes' `1`. -/
noncomputable def source :=
  ({ rel := Native.rel (program := program) (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128),
     proj := proj,
     eps := sourceEps,
     sound := .of_rbr source_rbr_knowledge_soundness (program.roundError_final interp sourceEps),
     eps_le := Configuration.SourceFront.eps_le_of_frac certified rfl sourceEps_le,
     oneNodes := oneNodes } :
    Configuration.SourceFront certified Native.RingW _)

instantiate_config GordieHowe.MLDSA44.Ring.Native.ROMParams
  from [GordieHowe.Configuration.CertifiedSource] renaming forkLowering → ringLowering
  (cp := certified) (src := source) at proofSystem

end GordieHowe.MLDSA44.Ring.Native.ROMParams
