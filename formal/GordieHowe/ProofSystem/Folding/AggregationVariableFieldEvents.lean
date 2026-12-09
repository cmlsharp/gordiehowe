-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariableFieldProtocol
public import GordieHowe.ProofSystem.Folding.AggregationFieldEvents

@[expose] public section

/-! # GKR and public-q switch failure of one committed field branch -/

namespace GordieHowe.Folding.AggregationVariableFieldEvents

open GKR GKRClaims SwitchChain
open AggregationVariableFieldProtocol
open AggregationFieldProtocol (withColumns)
open SwitchFlatSchedule (ShapeChain)
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (extra : Fin a → SwitchLink.Claim K O.code.k 16)
  (sh : ShapeChain K O.code.k d) (q : Fin d → ℕ)
  (root : Fin O.n → Fin 16 → K)
  (tr : BranchTape (a := a) O S nodes sh q)

def gkrBad : Prop := ∃ M, (withColumns O root).decodeMessage = some M ∧
  ¬NoChallengeFlip (sourceSound S nodes I pad).reduction ((), M)
    (gkr O S nodes sh q tr)

theorem checked_or_error (hpos : 0 < d)
    (hcheck : check O S nodes I pad extra sh q hpos root tr = true) :
    (∃ M, (withColumns O root).decodeMessage = some M ∧
      S.Satisfied (I.input () (assignment M)) ∧
      ∀ j, (extra j).Holds M) ∨
      gkrBad O S nodes I pad sh q root tr ∨
      bad O S nodes I pad extra sh q hpos root tr := by
  rcases valid_or_bad O S nodes I pad extra sh q hpos root tr hcheck
    with valid | err
  · let U := withColumns O root
    let base := UnmaskedGKR.initial U S nodes I pad ()
      (gkr O S nodes sh q tr) (factors O S nodes sh q tr)
    obtain ⟨fs, near, hbase, hopen⟩ := SwitchExtraClaims.appended base extra valid
    obtain ⟨gs, near', out⟩ := UnmaskedGKR.valid_output U S nodes I pad () _ _
      ⟨fs, near, hbase⟩
    have same : gs = fs := RSCode.nearby_unique near' near
    subst gs
    let R := (sourceSound S nodes I pad).reduction
    by_cases ok : NoChallengeFlip R ((), U.message fs) (gkr O S nodes sh q tr)
    · exact Or.inl ⟨U.message fs, U.decodeMessage_of_nearby near,
        ((sourceSound S nodes I pad).claim_iff () _).mp
          (claim_of_output_noFlip R _ _ out ok), hopen⟩
    · exact Or.inr (Or.inl ⟨_, U.decodeMessage_of_nearby near, ok⟩)
  · exact Or.inr (Or.inr err)

variable {b : ℕ}

theorem projected_or_error
    (C : ProjectedQuadratics.Batch K (Coordinate O.code.k) b)
    (v : AggregationFieldEvents.Presentation C)
    (r : Fin b → K) (P : v.source.PadIdx → Coordinate O.code.k)
    (hpos : 0 < d)
    (t : BranchTape O v.source nodes sh q
      (a := Fintype.card (ProjectedRootClaims.Index C) + a))
    (ok : check O v.source nodes v.inputs P
      (ProjectedRootClaims.combined C r extra) sh q hpos root t = true) :
    WalletPairGame.branchGood (withColumns O root) (C.system r) extra ∨
      gkrBad O v.source nodes v.inputs P sh q root t ∨
      bad O v.source nodes v.inputs P
        (ProjectedRootClaims.combined C r extra) sh q hpos root t := by
  apply (checked_or_error O _ nodes v.inputs P _ sh q root t hpos ok).imp_left
  rintro ⟨M, dec, hgkr, hroot⟩
  exact ⟨M, dec, (ProjectedRootClaims.checked_iff C r extra M).mp
    ⟨(v.correct _).mp hgkr, hroot⟩⟩

end GordieHowe.Folding.AggregationVariableFieldEvents
