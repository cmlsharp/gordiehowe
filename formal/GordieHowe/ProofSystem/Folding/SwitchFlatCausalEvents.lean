-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatEventDecomp
public import GordieHowe.ProofSystem.Folding.SwitchFlatCompiler
public import GordieHowe.Model.IOP.ChallengeEventReduction
public import GordieHowe.Model.IOP.CausalSound

@[expose] public section

/-!
# Causal prefix state for flat switch challenge events

Each full-table exception is assigned to the challenge that can create it.
The state records whether an assigned event has occurred in the available
typed transcript prefix. A local event is represented by a full extension
of that prefix; the pending count proof must show that its predicate uses
only data fixed before or at the assigned challenge.
-/

namespace GordieHowe.Folding.SwitchFlatCausalEvents

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatEventDecomp
open scoped NNReal

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev P := spec state d sh
abbrev Full := FullTr (fun _ : PUnit => P state d sh) term

/-- A full continuation witnesses the assigned event while matching the
entire available prefix through its challenge. -/
def localEvent (i : (P state d sh).ChallengeIdx) (_ : PUnit)
    (tr : (P state d sh).Transcript i.1.castSucc)
    (ch : (P state d sh).Challenge i) : Prop :=
  ∃ f : Full state d sh,
    (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (P state d sh).concat tr ch ∧
    eventAt state d sh f i

/-- Causal cumulative state for the single physical leaf. It is false
before the first assigned event and thereafter remains true. -/
def stateFn : CausalStateFn (fun _ : PUnit => P state d sh) term PUnit :=
  CausalStateFn.ofLeaf (P := fun _ : PUnit => P state d sh)
    (j := PUnit.unit)
    (fun k _ tr => IOP.ChallengeEventReduction.Occurred
      (P state d sh) (localEvent state d sh) k PUnit.unit tr)

theorem actual_event_local (f : Full state d sh)
    (i : (P state d sh).ChallengeIdx)
    (he : eventAt state d sh f i) :
    localEvent state d sh i PUnit.unit
      ((f (.here PUnit.unit)).take i.1.castSucc (Fin.le_last _))
      (f (.here PUnit.unit) i.1) := by
  refine ⟨f, ?_, he⟩
  have hc := (P state d sh).concat_take_succ
    ((f (.here PUnit.unit)).take i.1.succ (Fin.le_last _))
  convert hc.symm using 1 <;> funext j <;> rfl

theorem actual_event_occurred (f : Full state d sh)
    (i : (P state d sh).ChallengeIdx)
    (he : eventAt state d sh f i) :
    stateFn state d sh (.here PUnit.unit) (Fin.last (11*d+1)) PUnit.unit
      (f.ctx (.here PUnit.unit)) (f (.here PUnit.unit)) := by
  change IOP.ChallengeEventReduction.Occurred (P state d sh)
    (localEvent state d sh) (Fin.last (11*d+1)) PUnit.unit
    (f (.here PUnit.unit))
  refine ⟨i, by have := i.1.isLt; simp; omega, ?_⟩
  exact actual_event_local state d sh f i he

/-- Accepted physical transcripts with a failed causal root extraction
reach the causal cumulative-event state by the end of the flat stream. -/
theorem physical_failure_state_full [DecidableEq K]
    (f : Full state d sh) (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => P state d sh) term)
    (hfail : (PUnit.unit,
      SwitchFlatCausal.extractor state d sh c PUnit.unit (f.past c)) ∉
        SwitchFlatCausal.publicRel state) :
    stateFn state d sh (.here PUnit.unit) (Fin.last (11*d+1)) PUnit.unit
      (f.ctx (.here PUnit.unit)) (f (.here PUnit.unit)) := by
  obtain ⟨i, hi⟩ := physical_failure_has_challenge_event
    state d sh f hpos hv c hfail
  exact actual_event_occurred state d sh f i hi

/-- Physical acceptance and one failed causal extraction force a
false-to-true transition of the actual prefix state at some verifier
challenge. The per-challenge probability of that transition is the
remaining ROM/RBR counting obligation. -/
theorem physical_failure_has_flip [DecidableEq K]
    (f : Full state d sh) (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => P state d sh) term)
    (hfail : (PUnit.unit,
      SwitchFlatCausal.extractor state d sh c PUnit.unit (f.past c)) ∉
        SwitchFlatCausal.publicRel state) :
    ∃ c' : ChIdx (fun _ : PUnit => P state d sh) term,
      FlipAt (stateFn state d sh) c' PUnit.unit (f.past c') (f.challenges c') := by
  let Q := P state d sh
  let bad := localEvent state d sh
  let F := f (.here PUnit.unit)
  let S : (k : Fin (11*d+2)) → Q.Transcript k → Prop :=
    fun k tr => IOP.ChallengeEventReduction.Occurred Q bad k PUnit.unit tr
  have hnext : ∀ k : Fin (11*d+1), Q.dir k = .P_to_V →
      ∀ (tr : Q.Transcript k.castSucc) msg,
        ¬ S k.castSucc tr → ¬ S k.succ (Q.concat tr msg) := by
    intro k hk tr msg hn hs
    exact hn ((IOP.ChallengeEventReduction.occurred_concat_prover_iff
      Q bad hk PUnit.unit tr msg).mp hs)
  have hzero : ¬ S 0 (F.take 0 (Fin.zero_le _)) :=
    IOP.ChallengeEventReduction.not_occurred_zero Q bad PUnit.unit _
  have hfull : S (Fin.last (11*d+1)) F :=
    physical_failure_state_full state d sh f hpos hv c hfail
  obtain ⟨i, hi⟩ := ProtocolSpec.Transcript.exists_flip S hnext F hzero hfull
  refine ⟨⟨.here PUnit.unit, i⟩, ?_⟩
  simpa [FlipAt, stateFn, CausalStateFn.ofLeaf, S, F,
    FullTr.past, FullTr.challenges] using hi

/-- The deterministic `exists_flip` field of the stock causal knowledge
soundness interface, at the actual physical verifier and root extractor.
Only the per-challenge `rbr` field remains to complete that interface. -/
theorem exists_flip_of_physical_accept [DecidableEq K]
    (f : Full state d sh) (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f = true)
    (hfail : ∀ c : ChIdx (fun _ : PUnit => P state d sh) term,
      (PUnit.unit,
        SwitchFlatCausal.extractor state d sh c PUnit.unit (f.past c)) ∉
          SwitchFlatCausal.publicRel state) :
    ∃ c : ChIdx (fun _ : PUnit => P state d sh) term,
      FlipAt (stateFn state d sh) c PUnit.unit (f.past c) (f.challenges c) := by
  let first : Fin d := ⟨0, hpos⟩
  let c₀ : ChIdx (fun _ : PUnit => P state d sh) term :=
    ⟨.here PUnit.unit, SwitchFlatRead.batchIndex state d sh first⟩
  exact physical_failure_has_flip state d sh f hpos hv c₀ (hfail c₀)

/-- The exact remaining local-count interface: every assigned event must
be rare for a fresh challenge at each adversarial typed prefix. This
constructor uses the real physical verifier, causal root extractor, and
cumulative prefix state; it does not assume an RBR theorem. -/
theorem causalRBR_of_local_counts [DecidableEq K] (hpos : 0 < d)
    (ε : ChIdx (fun _ : PUnit => P state d sh) term → ℝ≥0)
    (hcount : ∀ (i : (P state d sh).ChallengeIdx)
      (tr : (P state d sh).Transcript i.1.castSucc),
      Pr[ch ← (P state d sh).Challenge i :
        localEvent state d sh i PUnit.unit tr ch] ≤
        ε ⟨.here PUnit.unit, i⟩) :
    CausalRBRKnowledgeSound (SwitchFlatCausal.publicRel state)
      (fun _ f => (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f)
      (SwitchFlatCausal.extractor state d sh) (stateFn state d sh) ε := by
  constructor
  · intro x f hv _ hfail
    cases x
    exact exists_flip_of_physical_accept state d sh f hpos hv hfail
  · intro c x past
    cases x
    cases c with
    | mk leaf i =>
      cases leaf with
      | here u =>
        cases u
        have hm : ∀ ch : (P state d sh).Challenge i,
            (PUnit.unit,
              SwitchFlatCausal.extractor state d sh
                ⟨.here PUnit.unit, i⟩ PUnit.unit past) ∉
                SwitchFlatCausal.publicRel state ∧
              FlipAt (stateFn state d sh)
                ⟨.here PUnit.unit, i⟩ PUnit.unit past ch →
            localEvent state d sh i PUnit.unit past.own ch := by
          intro ch h
          have hn : ¬ IOP.ChallengeEventReduction.Occurred
              (P state d sh) (localEvent state d sh) i.1.castSucc
              PUnit.unit past.own := h.2.1
          have hs : IOP.ChallengeEventReduction.Occurred
              (P state d sh) (localEvent state d sh) i.1.succ
              PUnit.unit ((P state d sh).concat past.own ch) := h.2.2
          exact ((IOP.ChallengeEventReduction.occurred_concat_challenge_iff
            (P state d sh) (localEvent state d sh) i PUnit.unit past.own ch).mp hs).resolve_left hn
        exact (GordieHowe.QROM.probUniform_mono hm).trans (hcount i past.own)

end GordieHowe.Folding.SwitchFlatCausalEvents
