-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.Certified
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.Frontend.Front
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.HonestFull
public import GordieHowe.Applications.MLDSA44.Ring.Tableaux
public import GordieHoweCerts.Generated.MLDSA44.Native.V2Params.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.NameFacts

@[expose] public section

/-!
# GordieHowe: the theorem at the realized program for `MLDSA44.Ring.Native.V2Params`

The source program's soundness of `Π_P₀` at the native ML-DSA-44 ring relation
(`GordieHowe.MLDSA44.Ring.Native.rel`) with SampleInBall's two challenges drawn twice
(`Ring.Native.redrawSourceSound` at the native frontend's hash view `MLDSA44.hashViewCore`,
`GordieHoweCerts/Applications/MLDSA44/Ring/Native/Frontend/Redraw.lean`): round-by-round knowledge
soundness at the one-draw errors and the phase bound at the squared errors `sourceEps`
(`Ring.Native.ringRedrawEpsSq`: `5143/|F_q^6|` at `member.table.gamma`, `2040/|F_q^6|` at
`signature.r`, `(264/2^128)²` and `(295/2^128)²` at the ring's images of SampleInBall's first
draws, `0` at the redraws), composed with the proof system in `iop_rbr_knowledge_soundness`. The
errors are within the generated bounds (`SourceFront.eps_le_of_frac_sq`, `sourceEps_le_of_none`,
`sourceEps_le_sq`). Circuit enforcement follows from the generated certificates.
-/

namespace GordieHowe.MLDSA44.Ring.Native.V2Params

open RealizedProgram RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP
open Generated.MLDSA44.Ring.Native.V2Params.Program (program)
open Generated.MLDSA44.Ring.Native.V2Params (interp ready ProofSystems certified choices)
open Generated.MLDSA44.Ring.Native.V2Params.Names (names)
open scoped NNReal

/-- **The proof system of `MLDSA44.Ring.Native.V2Params`**
(`GordieHowe.Generated.MLDSA44.Ring.Native.V2Params.proofSystem`): the generic per-field proof
system at the certificates' sources, whose circuits enforce their entries and accept the honest
inputs by the certificates. -/
abbrev proofSystem : ProofSystems :=
  Generated.MLDSA44.Ring.Native.V2Params.proofSystem

/-- **The round errors of `Π_P₀`'s challenges, SampleInBall drawn twice**
(`Native.ringRedrawEpsSq`): `5143/|F_q^6|` at `member.table.gamma`, `2040/|F_q^6|` at
`signature.r`, `(264/2^128)²` and `(295/2^128)²` at the ring's images of SampleInBall's first
draws, `0` at the redraws. -/
noncomputable abbrev sourceEps : ℕ → ℝ≥0 :=
  Native.ringRedrawEpsSq program RealizedProgram.fq6 RealizedProgram.gf128

/-- The ring program draws the image of `h2c.sample.select.delta` again (`NameFacts.redraws_eq`). -/
theorem redrawOf_select :
    ∃ j', program.redrawOf
      ((ringRedrawNames program).sampleSelectDelta + (names.nativeChallenges.base : ℕ)) = some j' := by
  rw [RealizedProgram.redrawOf, Generated.MLDSA44.Ring.Native.V2Params.NameFacts.redraws_eq]
  exact ⟨_, rfl⟩

/-- The ring program draws the image of `h2c.sample.mem.delta` again (`NameFacts.redraws_eq`). -/
theorem redrawOf_mem :
    ∃ j', program.redrawOf
      ((ringRedrawNames program).sampleMemDelta + (names.nativeChallenges.base : ℕ)) = some j' := by
  rw [RealizedProgram.redrawOf, Generated.MLDSA44.Ring.Native.V2Params.NameFacts.redraws_eq]
  exact ⟨_, rfl⟩

/-- The ring program does not draw `member.table.gamma` again (`NameFacts.redraws_eq`). -/
theorem redrawOf_gamma : program.redrawOf names.memberTableGamma = none := by
  rw [RealizedProgram.redrawOf, Generated.MLDSA44.Ring.Native.V2Params.NameFacts.redraws_eq]
  rfl

/-- The ring program does not draw `signature.r` again (`NameFacts.redraws_eq`). -/
theorem redrawOf_r : program.redrawOf names.signatureRChal = none := by
  rw [RealizedProgram.redrawOf, Generated.MLDSA44.Ring.Native.V2Params.NameFacts.redraws_eq]
  rfl

/-- **The nodes of the program contain `1`.** -/
theorem oneNodes : OneNodes interp Generated.MLDSA44.Ring.Native.V2Params.Honest.nodes := by
  intro p hp
  exact MLDSA44.Native.oneNodes (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128) p
    (by simp only [Generated.MLDSA44.Ring.Native.V2Params.Honest.nodes, List.mem_cons,
      List.not_mem_nil, or_false] at hp ⊢; tauto)

/-- **The errors at the source challenges the program does not draw again are within their
fractions**: `member.table.gamma`'s and `signature.r`'s numerically; the redraws' are `0`
(`Native.ringRedrawEpsSq_eq_zero_of_redrawOf_none`). -/
theorem sourceEps_le_of_none (j : ℕ) (hj : program.IsSourceChal j)
    (hr : program.redrawOf j = none) :
    sourceEps j ≤ ((choices.src j).1 : ℝ≥0) / (choices.src j).2 := by
  have hc : Fintype.card (interp 0).K = 8380417 ^ 6 := by convert mldsaNativeField_card <;> rfl
  by_cases h0 : j = names.memberTableGamma
  · subst h0
    change (if (names.memberTableGamma : ℕ) = names.memberTableGamma then
      ((5143 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K else _) ≤ _
    rw [if_pos rfl, hc]
    simp only [FigureChoices.src,
      Generated.MLDSA44.Ring.Native.V2Params.Names.memberTableGamma_val, List.getD_cons_zero]
    norm_num [pGold]
  by_cases h1 : j = names.signatureRChal
  · subst h1
    change (if (names.signatureRChal : ℕ) = names.memberTableGamma then _ else
      if (names.signatureRChal : ℕ) = names.signatureRChal then
        ((2040 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K else _) ≤ _
    rw [if_neg (by decide), if_pos rfl, hc]
    simp only [FigureChoices.src,
      Generated.MLDSA44.Ring.Native.V2Params.Names.signatureRChal_val, List.getD_cons_zero,
      List.getD_cons_succ]
    norm_num
  rw [show sourceEps j = 0 from
    Native.ringRedrawEpsSq_eq_zero_of_redrawOf_none redrawOf_select redrawOf_mem hj hr h0 h1]
  exact zero_le

/-- **The errors at the first draws are within their fractions' numerators over `2^128`,
squared** (`Native.ringRedrawEpsSq_le_sq` at the generated numerators `264` and `295`). -/
theorem sourceEps_le_sq (j j' : ℕ) (hj : program.IsSourceChal j)
    (hr : program.redrawOf j = some j') :
    sourceEps j ≤
      (((choices.src j).1 : ℝ≥0) / Fintype.card (interp (program.chalField j)).K) ^ 2 :=
  Native.ringRedrawEpsSq_le_sq redrawOf_gamma redrawOf_r
    Generated.MLDSA44.Ring.Native.V2Params.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.2.1
    Generated.MLDSA44.Ring.Native.V2Params.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.2.1
    (num := fun j => (choices.src j).1)
    (by decide +kernel) (by decide +kernel) j j' hj hr

/-- **The source program's soundness of `MLDSA44.Ring.Native.V2Params`**
(`Configuration.SourceFront`): the source program sound at the squared errors
(`Native.redrawSourceSound` at `MLDSA44.hashViewCore`), within the generated bounds
(`sourceEps_le_of_none`, `sourceEps_le_sq`), and the honest nodes' `1`. -/
noncomputable def source :=
  ({ rel := Native.rel (program := program) (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128),
     proj := proj,
     eps := sourceEps,
     sound := Native.redrawSourceSound MLDSA44.hashViewCore,
     eps_le := Configuration.SourceFront.eps_le_of_frac_sq certified sourceEps_le_of_none
       sourceEps_le_sq,
     oneNodes := oneNodes } :
    Configuration.SourceFront certified Native.RingW _)

instantiate_config GordieHowe.MLDSA44.Ring.Native.V2Params
  from [GordieHowe.Configuration.CertifiedSource] renaming forkLowering → ringLowering
  (cp := certified) (src := source) at proofSystem

end GordieHowe.MLDSA44.Ring.Native.V2Params
