-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldProtocol
public import GordieHowe.ProofSystem.Folding.SwitchFlatCausalEvents

@[expose] public section

/-!
# Restoring a committed root in a round-by-round claim proof

An isolated switch commits its parent at round zero. In an aggregate the
joint header supplies that commitment. The stock message-removal theorem
transports every round error while making the two verifiers identical.
-/

namespace GordieHowe.Folding.AggregationSwitchProof

open IOP SwitchChain SwitchFlatSchedule SwitchFlatCausalEvents SwitchTerminalProtocol
  AggregationFieldProtocol
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d) (pos : 0 < d)


def rootValid (r : ParentColumns s) : Prop :=
  ({s with O := withColumns s.O r} : State K).Valid

noncomputable def fullCheck (r : ParentColumns s) (tr : (SwitchFlatSchedule.spec s d sh).Transcript (Fin.last _)) : Bool :=
  decide (SwitchFlatCausal.rootColumns s d sh (fun _ => tr) = r) &&
    (SwitchFlatRecursive.physicalModel s d sh pos).V PUnit.unit (fun _ => tr)

def event (i : (SwitchFlatSchedule.spec s d sh).ChallengeIdx) (_ : ParentColumns s)
    (past : (SwitchFlatSchedule.spec s d sh).Transcript i.1.castSucc) (ch : (SwitchFlatSchedule.spec s d sh).Challenge i) : Prop :=
  SwitchFlatCausalEvents.localEvent s d sh i PUnit.unit.{1} past ch

theorem failure (r : ParentColumns s) (tr : (SwitchFlatSchedule.spec s d sh).Transcript (Fin.last _))
    (ok : fullCheck s d sh pos r tr = true) :
    rootValid s r ∨ ChallengeEventReduction.Occurred (SwitchFlatSchedule.spec s d sh) (event s d sh) (Fin.last _) r tr := by
  obtain ⟨eqr,hv⟩ := Bool.and_eq_true_iff.mp ok
  have hr := of_decide_eq_true eqr
  rcases SwitchFlatStageTransport.physical_accept_implies_valid_or_bad s d sh (fun _ => tr) pos hv with h | err
  · left
    change ({s with O := withColumns s.O (SwitchFlatCausal.rootColumns s d sh (fun _ => tr))} : State K).Valid at h
    rwa [hr] at h
  · obtain ⟨t,ht⟩ := SwitchFlatBadEvents.chain_badEvent_has_stage s d sh (fun _ => tr) pos err
    obtain ⟨i,hi⟩ := SwitchFlatEventDecomp.stageBad_has_event s d sh (fun _ => tr) t ht
    exact Or.inr ⟨i,i.1.isLt,actual_event_local s d sh (fun _ => tr) i hi⟩

variable (ε : (SwitchFlatSchedule.spec s d sh).ChallengeIdx → ℝ≥0)
  (counts : ∀ (i : (SwitchFlatSchedule.spec s d sh).ChallengeIdx) (past : (SwitchFlatSchedule.spec s d sh).Transcript i.1.castSucc),
    IOP.probUniform ((SwitchFlatSchedule.spec s d sh).Challenge i) (SwitchFlatCausalEvents.localEvent s d sh i PUnit.unit.{1} past) ≤ ε i)

noncomputable def fullProof : ClaimProof (SwitchFlatSchedule.spec s d sh) (ParentColumns s) ε := by
  let R := ChallengeEventReduction.reduction (SwitchFlatSchedule.spec s d sh) (event s d sh) (rootValid s)
    (fun r tr => fullCheck s d sh pos r tr = true) ε
    (fun r i past => (card_le_iff_probUniform_le _ _ _).mpr (counts i past))
    (failure s d sh pos)
  exact ⟨R.claim,fullCheck s d sh pos,R.S,R.start,R.next,R.full,R.rbr⟩

noncomputable def tailProof : ClaimProof (Tail s d sh) (ParentColumns s)
    (fun i => ε (ProtocolSpec.dropChallengeIdx i)) :=
  (fullProof s d sh pos ε counts).dropMsg (s := 0) rfl id id

theorem tail_claim (r : ParentColumns s) :
    (tailProof s d sh pos ε counts).claim r ↔ rootValid s r := Iff.rfl

theorem tail_verifier (r : ParentColumns s) (t : (Tail s d sh).Transcript (Fin.last _)) :
    (tailProof s d sh pos ε counts).V r t =
      (SwitchFlatRecursive.physicalModel s d sh pos).V PUnit.unit (restore s d sh r t) := by
  change (decide (SwitchFlatCausal.rootColumns s d sh (restore s d sh r t) = r) && _) = _
  simp only [restore_root,decide_true,Bool.true_and]
  rfl

end GordieHowe.Folding.AggregationSwitchProof
