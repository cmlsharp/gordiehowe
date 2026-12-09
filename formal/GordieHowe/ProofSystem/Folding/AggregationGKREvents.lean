-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldEvents

@[expose] public section

/-!
# Local soundness of each GKR challenge in the aggregate

The early field commitment fixes the decoder's result before GKR begins.
Every possible continuation gives the same decoder input. A missing
decode gives no GKR event, and a successful decode selects exactly one
ordinary GKR state reduction at every prover prefix.
-/

namespace GordieHowe.Folding.AggregationGKREvents

open IOP GKR GKRClaims SwitchChain AggregationFieldProtocol AggregationFieldEvents
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (root : Fin O.n → Fin 16 → K)


abbrev protocol := (S.interaction nodes).spec
noncomputable abbrev reduction := (sourceSound S nodes I pad).reduction
local notation "Q" => protocol S nodes
local notation "red" => reduction O S nodes I pad

def localEvent (i : (Q).ChallengeIdx) (past : (Q).Transcript i.1.castSucc) (ch : (Q).Challenge i) : Prop :=
  ∃ M, (withColumns O root).decodeMessage = some M ∧
    ¬(red).S i.1.castSucc ((),M) past ∧ (red).S i.1.succ ((),M) ((Q).concat past ch)

theorem local_count (i : (Q).ChallengeIdx) (past : (Q).Transcript i.1.castSucc) :
    ((Finset.univ.filter (localEvent O S nodes I pad root i past)).card : ℝ≥0) ≤
      S.error nodes i * Fintype.card ((Q).Challenge i) := by
  cases h : (withColumns O root).decodeMessage with
  | none =>
    have he : Finset.univ.filter (localEvent O S nodes I pad root i past) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro ch _ ⟨M,hm,_⟩
      simp [h] at hm
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact zero_le
  | some M =>
    have same (ch : (Q).Challenge i) : localEvent O S nodes I pad root i past ch ↔
        (¬(red).S i.1.castSucc ((),M) past ∧ (red).S i.1.succ ((),M) ((Q).concat past ch)) := by
      simp [localEvent,h]
    simpa only [same] using (red).rbr ((),M) i past

theorem error_has_round (sh : SwitchFlatSchedule.ShapeChain K O.code.k d)
    (tr : BranchTape (a := a) O S nodes sh) (h : gkrBad O S nodes I pad sh root tr) :
    ∃ i : (Q).ChallengeIdx, localEvent O S nodes I pad root i
      ((gkr O S nodes sh tr).take i.1.castSucc (Fin.le_last _)) (gkr O S nodes sh tr i.1) := by
  obtain ⟨M,hm,hflip⟩ := h
  unfold NoChallengeFlip at hflip
  push Not at hflip
  obtain ⟨i,after,before⟩ := hflip
  refine ⟨i,M,hm,before,?_⟩
  let t := gkr O S nodes sh tr
  have he : (Q).concat (t.take i.1.castSucc (Fin.le_last _)) (t i.1) =
      t.take i.1.succ (Fin.le_last _) :=
    (Q).concat_take_succ (t.take i.1.succ (Fin.le_last _))
  rw [he]
  exact after

end GordieHowe.Folding.AggregationGKREvents
