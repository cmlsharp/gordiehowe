-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatScalarLocal
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSparseTransport
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatCompiler
public import GordieHowe.Model.IOP.ChallengeEventReduction

@[expose] public section

/-! # Causal cumulative event on variable-q physical prefixes -/

namespace GordieHowe.Folding.SwitchVariableFlatCausalEvents

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term stageOf)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatEventDecomp
open scoped NNReal

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

noncomputable local instance challengeFintype
    (i : (spec state d sh q).ChallengeIdx) :
    Fintype ((spec state d sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype state d sh q i

local instance challengeNonempty
    [hcert : Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)]
    (i : (spec state d sh q).ChallengeIdx) :
    Nonempty ((spec state d sh q).Challenge i) := by
  change Nonempty ((spec state d sh q).Type i.1)
  simp only [spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | (apply Fintype.card_pos_iff.mp
           rw [SwitchVariableQuery.query_card]
           exact Nat.choose_pos (hcert.out ⟨stageOf d i.1, by omega⟩))
        | (split <;> infer_instance)
    · infer_instance

abbrev P := spec state d sh q
abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

def localEvent (i : (P state d sh q).ChallengeIdx) (_ : PUnit)
    (tr : (P state d sh q).Transcript i.1.castSucc)
    (ch : (P state d sh q).Challenge i) : Prop :=
  ∃ f : Full state d sh q,
    (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (P state d sh q).concat tr ch ∧
    eventAt state d sh q f i

def stateFn : CausalStateFn (fun _ : PUnit => P state d sh q) term PUnit :=
  CausalStateFn.ofLeaf (P := fun _ : PUnit => P state d sh q)
    (j := PUnit.unit)
    (fun k _ tr => IOP.ChallengeEventReduction.Occurred
      (P state d sh q) (localEvent state d sh q) k PUnit.unit tr)

theorem actual_event_local (f : Full state d sh q)
    (i : (P state d sh q).ChallengeIdx)
    (he : eventAt state d sh q f i) :
    localEvent state d sh q i PUnit.unit
      ((f (.here PUnit.unit)).take i.1.castSucc (Fin.le_last _))
      (f (.here PUnit.unit) i.1) := by
  refine ⟨f, ?_, he⟩
  have hc := (P state d sh q).concat_take_succ
    ((f (.here PUnit.unit)).take i.1.succ (Fin.le_last _))
  convert hc.symm using 1 <;> funext j <;> rfl

theorem actual_event_occurred (f : Full state d sh q)
    (i : (P state d sh q).ChallengeIdx)
    (he : eventAt state d sh q f i) :
    stateFn state d sh q (.here PUnit.unit) (Fin.last (11*d+1)) PUnit.unit
      (f.ctx (.here PUnit.unit)) (f (.here PUnit.unit)) := by
  change IOP.ChallengeEventReduction.Occurred (P state d sh q)
    (localEvent state d sh q) (Fin.last (11*d+1)) PUnit.unit
    (f (.here PUnit.unit))
  refine ⟨i, by have := i.1.isLt; simp; omega, ?_⟩
  exact actual_event_local state d sh q f i he

theorem physical_failure_state_full [DecidableEq K]
    (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => P state d sh q) term)
    (hfail : (PUnit.unit,
      SwitchVariableFlatCausal.extractor state d sh q c PUnit.unit (f.past c)) ∉
        SwitchVariableFlatCausal.publicRel state) :
    stateFn state d sh q (.here PUnit.unit) (Fin.last (11*d+1)) PUnit.unit
      (f.ctx (.here PUnit.unit)) (f (.here PUnit.unit)) := by
  obtain ⟨i, hi⟩ := physical_failure_has_challenge_event
    state d sh q f hpos hv c hfail
  exact actual_event_occurred state d sh q f i hi

/-- Physical acceptance and one failed causal extraction force a
false-to-true transition of the actual prefix state at some verifier
challenge. The per-challenge probability of that transition is the
remaining ROM/RBR counting obligation. -/
theorem physical_failure_has_flip [DecidableEq K]
    (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => P state d sh q) term)
    (hfail : (PUnit.unit,
      SwitchVariableFlatCausal.extractor state d sh q c PUnit.unit (f.past c)) ∉
        SwitchVariableFlatCausal.publicRel state) :
    ∃ c' : ChIdx (fun _ : PUnit => P state d sh q) term,
      FlipAt (stateFn state d sh q) c' PUnit.unit (f.past c') (f.challenges c') := by
  let Q := P state d sh q
  let bad := localEvent state d sh q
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
    physical_failure_state_full state d sh q f hpos hv c hfail
  obtain ⟨i, hi⟩ := ProtocolSpec.Transcript.exists_flip S hnext F hzero hfull
  refine ⟨⟨.here PUnit.unit, i⟩, ?_⟩
  simpa [FlipAt, stateFn, CausalStateFn.ofLeaf, S, F,
    FullTr.past, FullTr.challenges] using hi

/-- The deterministic `exists_flip` field of the stock causal knowledge
soundness interface, at the actual physical verifier and root extractor.
Only the per-challenge `rbr` field remains to complete that interface. -/
theorem exists_flip_of_physical_accept [DecidableEq K]
    (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true)
    (hfail : ∀ c : ChIdx (fun _ : PUnit => P state d sh q) term,
      (PUnit.unit,
        SwitchVariableFlatCausal.extractor state d sh q c PUnit.unit (f.past c)) ∉
          SwitchVariableFlatCausal.publicRel state) :
    ∃ c : ChIdx (fun _ : PUnit => P state d sh q) term,
      FlipAt (stateFn state d sh q) c PUnit.unit (f.past c) (f.challenges c) := by
  let first : Fin d := ⟨0, hpos⟩
  let c₀ : ChIdx (fun _ : PUnit => P state d sh q) term :=
    ⟨.here PUnit.unit, SwitchVariableFlatRead.batchIndex state d sh q first⟩
  exact physical_failure_has_flip state d sh q f hpos hv c₀ (hfail c₀)

/-- The exact remaining local-count interface: every assigned event must
be rare for a fresh challenge at each adversarial typed prefix. This
constructor uses the real physical verifier, causal root extractor, and
cumulative prefix state; it does not assume an RBR theorem. -/
theorem causalRBR_of_local_counts [DecidableEq K]
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)] (hpos : 0 < d)
    (ε : ChIdx (fun _ : PUnit => P state d sh q) term → ℝ≥0)
    (hcount : ∀ (i : (P state d sh q).ChallengeIdx)
      (tr : (P state d sh q).Transcript i.1.castSucc),
      Pr[ch ← (P state d sh q).Challenge i :
        localEvent state d sh q i PUnit.unit tr ch] ≤
        ε ⟨.here PUnit.unit, i⟩) :
    CausalRBRKnowledgeSound (SwitchVariableFlatCausal.publicRel state)
      (fun _ f => (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f)
      (SwitchVariableFlatCausal.extractor state d sh q) (stateFn state d sh q) ε := by
  constructor
  · intro x f hv _ hfail
    cases x
    exact exists_flip_of_physical_accept state d sh q f hpos hv hfail
  · intro c x past
    cases x
    cases c with
    | mk leaf i =>
      cases leaf with
      | here u =>
        cases u
        have hm : ∀ ch : (P state d sh q).Challenge i,
            (PUnit.unit,
              SwitchVariableFlatCausal.extractor state d sh q
                ⟨.here PUnit.unit, i⟩ PUnit.unit past) ∉
                SwitchVariableFlatCausal.publicRel state ∧
              FlipAt (stateFn state d sh q)
                ⟨.here PUnit.unit, i⟩ PUnit.unit past ch →
            localEvent state d sh q i PUnit.unit past.own ch := by
          intro ch h
          have hn : ¬ IOP.ChallengeEventReduction.Occurred
              (P state d sh q) (localEvent state d sh q) i.1.castSucc
              PUnit.unit past.own := h.2.1
          have hs : IOP.ChallengeEventReduction.Occurred
              (P state d sh q) (localEvent state d sh q) i.1.succ
              PUnit.unit ((P state d sh q).concat past.own ch) := h.2.2
          exact ((IOP.ChallengeEventReduction.occurred_concat_challenge_iff
            (P state d sh q) (localEvent state d sh q) i PUnit.unit past.own ch).mp hs).resolve_left hn
        exact (GordieHowe.QROM.probUniform_mono hm).trans (hcount i past.own)

end GordieHowe.Folding.SwitchVariableFlatCausalEvents
