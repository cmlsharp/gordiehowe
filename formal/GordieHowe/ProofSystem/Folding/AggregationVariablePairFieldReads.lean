-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairSparseSwitch

@[expose] public section

/-!
# Sparse verification of one complete field branch

The plain front fixes the GKR terminal claims and disclosed factors.
For this fixed claim vector the only additional reads are the sampled
columns of the early root or of the subsequent child commitments.
-/

namespace GordieHowe.Folding.AggregationVariablePairFieldReads

open IOP SPBCS ProtocolSpec SwitchChain SwitchFlatSchedule
  AggregationVariablePairProtocol AggregationVariableFieldEvents WalletPairGame GKRClaims ProjectedQuadratics
  AggregationVariableFieldProtocol AggregationVariablePairShape AggregationPositions AggregationVariablePairOpeningSchedule
  AggregationViewAgreement

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b a : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)

abbrev Branch := BranchTape (a := a) O V.presentation.source V.nodes V.shapes V.q
abbrev Columns (O : Oracle K) := Fin O.n → Fin 16 → K

noncomputable def byPlace (r r' : Columns O) (t u : Branch (a := a) C V)
    (x : FieldAddress (a := a) C V) : Prop :=
  match place C V x with
  | .inl j => r j = r' j
  | .inr p => leafAt (fieldShapes C V a) t u p

theorem at_switch (r r' : Columns O) (t u : Branch (a := a) C V) (x : FieldAddress (a := a) C V)
    (h : byPlace C V r r' t u x) :
    AggregationVariablePairSparseSwitch.readAt (state C V a) V.depth V.shapes V.q r r' t.right u.right x := by
  unfold byPlace place at h
  unfold AggregationVariablePairSparseSwitch.readAt
  by_cases hz : x.1.val = 0
  · simp only [dite_eq_left hz] at h ⊢
    have e : AggregationVariablePairSparseSwitch.index0 (state C V a) V.depth V.shapes x hz =
        columns0 C V x hz := Fin.ext rfl
    rw [e]
    exact h
  · simp only [dite_eq_right hz] at h ⊢
    exact (leaf_right _ _ t u _).mp h

noncomputable def atFront (extra : Fin a → SwitchLink.Claim K O.code.k 16)
    (f : ((V.presentation.source.interaction V.nodes).spec ++ one .P_to_V (UnmaskedGKR.Factors
      V.presentation.source)).Transcript (Fin.last _))
    (r : Columns O) (t : AggregationVariablePairSparseSwitch.Tape (state C V a) V.depth V.shapes V.q) : Bool :=
  let s := SwitchExtraClaims.append (UnmaskedGKR.initial O V.presentation.source V.nodes
    V.presentation.inputs V.pad () f.left (oneValue f.right)) extra
  (SwitchVariableFlatRecursive.physicalModel s V.depth V.shapes V.q V.positive).V PUnit.unit
    (restore s V.depth V.shapes V.q r t)

theorem check_agree (extra extra' : Fin a → SwitchLink.Claim K O.code.k 16)
    (r r' : Columns O) (t u : Branch (a := a) C V)
    (he : extra = extra') (front : t.left = u.left) (hc : SameChallenges t u)
    (hp : SamePlain (fieldShapes C V a) t u)
    (hl : ∀ x ∈ AggregationVariablePairOpeningSchedule.set C V (fun i => t i.1), byPlace C V r r' t u x) :
    AggregationVariableFieldProtocol.check O V.presentation.source V.nodes V.presentation.inputs V.pad extra V.shapes V.q V.positive r t =
      AggregationVariableFieldProtocol.check O V.presentation.source V.nodes V.presentation.inputs V.pad extra' V.shapes V.q V.positive r' u := by
  change atFront C V extra t.left r t.right = atFront C V extra' u.left r' u.right
  rw [← he,← front]
  apply AggregationVariablePairSparseSwitch.check_agree
  · exact challenges_right hc
  · exact plains_right hp
  · exact fun x hx => at_switch C V r r' t u x (hl x hx)

end GordieHowe.Folding.AggregationVariablePairFieldReads
