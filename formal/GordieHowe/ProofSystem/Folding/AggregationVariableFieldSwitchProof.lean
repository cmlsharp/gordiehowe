-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariableFieldProtocol
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatAllCounts


@[expose] public section

/-!
# Restoring a committed root in a round-by-round claim proof

An isolated switch commits its parent at round zero. In an aggregate the
joint header supplies that commitment. The stock message-removal theorem
transports every round error while making the two verifiers identical.
-/

namespace GordieHowe.Folding.AggregationVariableFieldSwitchProof

open IOP SwitchChain SwitchTerminalProtocol
open SwitchFlatSchedule (ShapeChain)
open SwitchVariableFlatSchedule
open SwitchVariableFlatCausalEvents
open AggregationVariableFieldProtocol
open AggregationFieldProtocol (withColumns)
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d) (q : Fin d → ℕ) (pos : 0 < d)

noncomputable local instance challengeFintype
    (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) :
    Fintype ((SwitchVariableFlatSchedule.spec s d sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype s d sh q i

local instance challengeNonempty
    [hcert : Fact (∀ stage, q stage ≤ sh.nodeN s.O.n ⟨stage.val, by omega⟩)]
    (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) :
    Nonempty ((SwitchVariableFlatSchedule.spec s d sh q).Challenge i) := by
  change Nonempty ((SwitchVariableFlatSchedule.spec s d sh q).Type i.1)
  simp only [SwitchVariableFlatSchedule.spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | (apply Fintype.card_pos_iff.mp
           rw [SwitchVariableQuery.query_card]
           exact Nat.choose_pos (hcert.out
             ⟨SwitchFlatSchedule.stageOf d i.1, by omega⟩))
        | (split <;> infer_instance)
    · infer_instance


def rootValid (r : ParentColumns s) : Prop :=
  ({s with O := withColumns s.O r} : State K).Valid

noncomputable def fullCheck (r : ParentColumns s) (tr : (SwitchVariableFlatSchedule.spec s d sh q).Transcript (Fin.last _)) : Bool :=
  decide (SwitchVariableFlatCausal.rootColumns s d sh q (fun _ => tr) = r) &&
    (SwitchVariableFlatRecursive.physicalModel s d sh q pos).V PUnit.unit (fun _ => tr)

def event (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) (_ : ParentColumns s)
    (past : (SwitchVariableFlatSchedule.spec s d sh q).Transcript i.1.castSucc) (ch : (SwitchVariableFlatSchedule.spec s d sh q).Challenge i) : Prop :=
  SwitchVariableFlatCausalEvents.localEvent s d sh q i PUnit.unit.{1} past ch

theorem failure (r : ParentColumns s) (tr : (SwitchVariableFlatSchedule.spec s d sh q).Transcript (Fin.last _))
    (ok : fullCheck s d sh q pos r tr = true) :
    rootValid s r ∨ ChallengeEventReduction.Occurred (SwitchVariableFlatSchedule.spec s d sh q) (event s d sh q) (Fin.last _) r tr := by
  obtain ⟨eqr,hv⟩ := Bool.and_eq_true_iff.mp ok
  have hr := of_decide_eq_true eqr
  rcases SwitchVariableFlatStageTransport.physical_accept_implies_valid_or_bad s d sh q (fun _ => tr) pos hv with h | err
  · left
    change ({s with O := withColumns s.O (SwitchVariableFlatCausal.rootColumns s d sh q (fun _ => tr))} : State K).Valid at h
    rwa [hr] at h
  · obtain ⟨t,ht⟩ := SwitchVariableFlatBadEvents.chain_badEvent_has_stage s d sh q (fun _ => tr) pos err
    obtain ⟨i,hi⟩ := SwitchVariableFlatEventDecomp.stageBad_has_event s d sh q (fun _ => tr) t ht
    exact Or.inr ⟨i,i.1.isLt,actual_event_local s d sh q (fun _ => tr) i hi⟩

variable [Fact (∀ stage, q stage ≤ sh.nodeN s.O.n ⟨stage.val, by omega⟩)]

variable (ε : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx → ℝ≥0)
  (counts : ∀ (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) (past : (SwitchVariableFlatSchedule.spec s d sh q).Transcript i.1.castSucc),
    IOP.probUniform ((SwitchVariableFlatSchedule.spec s d sh q).Challenge i) (SwitchVariableFlatCausalEvents.localEvent s d sh q i PUnit.unit.{1} past) ≤ ε i)

noncomputable def fullProof : ClaimProof (SwitchVariableFlatSchedule.spec s d sh q) (ParentColumns s) ε := by
  let R := ChallengeEventReduction.reduction (SwitchVariableFlatSchedule.spec s d sh q) (event s d sh q) (rootValid s)
    (fun r tr => fullCheck s d sh q pos r tr = true) ε
    (fun r i past => (card_le_iff_probUniform_le _ _ _).mpr (counts i past))
    (failure s d sh q pos)
  exact ⟨R.claim,fullCheck s d sh q pos,R.S,R.start,R.next,R.full,R.rbr⟩

noncomputable def tailProof : ClaimProof (Tail s d sh q) (ParentColumns s)
    (fun i => ε (ProtocolSpec.dropChallengeIdx i)) :=
  (fullProof s d sh q pos ε counts).dropMsg (s := 0) rfl id id

theorem tail_claim (r : ParentColumns s) :
    (tailProof s d sh q pos ε counts).claim r ↔ rootValid s r := Iff.rfl

theorem tail_verifier (r : ParentColumns s) (t : (Tail s d sh q).Transcript (Fin.last _)) :
    (tailProof s d sh q pos ε counts).V r t =
      (SwitchVariableFlatRecursive.physicalModel s d sh q pos).V PUnit.unit (restore s d sh q r t) := by
  change (decide (SwitchVariableFlatCausal.rootColumns s d sh q (restore s d sh q r t) = r) && _) = _
  simp only [restore_root,decide_true,Bool.true_and]
  rfl

/-- The actual public-q field switch claim proof, with every local
hypergeometric and scalar error discharged on the complete commitment. -/
noncomputable def certifiedFullProof :
    ClaimProof (SwitchVariableFlatSchedule.spec s d sh q) (ParentColumns s)
      (SwitchVariableFlatAllCounts.errorAt s d sh q) :=
  fullProof s d sh q pos (SwitchVariableFlatAllCounts.errorAt s d sh q)
    (fun i past => SwitchVariableFlatAllCounts.local_count s d sh q i past)

noncomputable def certifiedTailProof :
    ClaimProof (Tail s d sh q) (ParentColumns s)
      (fun i => SwitchVariableFlatAllCounts.errorAt s d sh q
        (ProtocolSpec.dropChallengeIdx i)) :=
  (certifiedFullProof s d sh q pos).dropMsg (s := 0) rfl id id

theorem certified_tail_claim (r : ParentColumns s) :
    (certifiedTailProof s d sh q pos).claim r ↔ rootValid s r := Iff.rfl

theorem certified_tail_verifier (r : ParentColumns s)
    (t : (Tail s d sh q).Transcript (Fin.last _)) :
    (certifiedTailProof s d sh q pos).V r t =
      (SwitchVariableFlatRecursive.physicalModel s d sh q pos).V
        PUnit.unit (restore s d sh q r t) := by
  exact tail_verifier s d sh q pos
    (SwitchVariableFlatAllCounts.errorAt s d sh q)
    (fun i past => SwitchVariableFlatAllCounts.local_count s d sh q i past)
    r t

end GordieHowe.Folding.AggregationVariableFieldSwitchProof
