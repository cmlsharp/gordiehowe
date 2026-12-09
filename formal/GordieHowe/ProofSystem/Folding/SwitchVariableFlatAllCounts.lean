-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatCausalEvents
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatCompiler
public import GordieHowe.ProofSystem.Folding.SwitchFlatAllCounts

@[expose] public section

/-! # All variable-q verifier challenge classes and local full-table counts -/

namespace GordieHowe.Folding.SwitchVariableFlatAllCounts

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
  (ShapeChain stageOf slotOf stageOf_lt term query_stage query_round)
open GordieHowe.Folding.SwitchFlatRead (stageRound stageRound_stage stageRound_slot)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead (batchIndex pointIndex)
open GordieHowe.Folding.SwitchVariableFlatEventDecomp (queryIndex)
open GordieHowe.Folding.SwitchFlatSemantics (parentTemplate)
open GordieHowe.Folding.SwitchVariableFlatBatchLocal
open GordieHowe.Folding.SwitchVariableFlatScalarLocal
open GordieHowe.Folding.SwitchVariableFlatQueryLocal
open GordieHowe.Folding.SwitchVariableFlatCausalEvents
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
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

theorem challenge_ne_zero (i : (spec state d sh q).ChallengeIdx) :
    i.1.val ≠ 0 := by
  intro hz
  have hd := i.2
  have he : i.1 = 0 := Fin.ext hz
  rw [he] at hd
  simp [spec] at hd

theorem challenge_cases (i : (spec state d sh q).ChallengeIdx) :
    ∃ s : Fin d,
      i = batchIndex state d sh q s ∨
      (∃ j : Fin 4, i = pointIndex state d sh q s j) ∨
      i = queryIndex state d sh q s := by
  have hi0 := challenge_ne_zero state d sh q i
  have hstage : stageOf d i.1 < d := stageOf_lt d i.1 hi0
  let s : Fin d := ⟨stageOf d i.1, hstage⟩
  have hval : i.1.val = 11*s.val+1+slotOf d i.1 := by
    have hh := Nat.mod_add_div (i.1.val - 1) 11
    dsimp [s, stageOf, slotOf]
    omega
  have hslots : slotOf d i.1 = 0 ∨ slotOf d i.1 = 2 ∨
      slotOf d i.1 = 4 ∨ slotOf d i.1 = 6 ∨
      slotOf d i.1 = 8 ∨ slotOf d i.1 = 10 := by
    by_contra hn
    have hp : (spec state d sh q).dir i.1 = .P_to_V := by
      simp [spec, hi0, hn]
    have hd := i.2
    rw [hp] at hd
    cases hd
  refine ⟨s, ?_⟩
  rcases hslots with h0 | h2 | h4 | h6 | h8 | h10
  · left
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+1+0
    omega
  · right; left; refine ⟨0, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+1+(2*0+2)
    omega
  · right; left; refine ⟨1, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+1+(2*1+2)
    omega
  · right; left; refine ⟨2, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+1+(2*2+2)
    omega
  · right; left; refine ⟨3, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+1+(2*3+2)
    omega
  · right; right
    apply Subtype.ext
    apply Fin.ext
    change i.1.val = 11*s.val+11
    omega

def challengeStage (i : (spec state d sh q).ChallengeIdx) : Fin d :=
  ⟨stageOf d i.1,
    stageOf_lt d i.1 (challenge_ne_zero state d sh q i)⟩

theorem challengeStage_batch (s : Fin d) :
    challengeStage state d sh q (batchIndex state d sh q s) = s := by
  apply Fin.ext
  exact stageRound_stage d s 0

theorem challengeStage_point (s : Fin d) (j : Fin 4) :
    challengeStage state d sh q (pointIndex state d sh q s j) = s := by
  apply Fin.ext
  exact stageRound_stage d s ⟨2*j.val+2, by omega⟩

theorem challengeStage_query (s : Fin d) :
    challengeStage state d sh q (queryIndex state d sh q s) = s := by
  apply Fin.ext
  exact query_stage d s

noncomputable def batchBound : ℝ≥0 := 1 / Fintype.card K

noncomputable def pointBound (s : Fin d) : ℝ≥0 :=
  (2 / Fintype.card K : ℝ≥0) +
    (((8 * sh.nodeN state.O.n ⟨s.val, by omega⟩ : ℕ) : ℝ≥0) /
      Fintype.card K : ℝ≥0)

noncomputable def queryBound (s : Fin d) : ℝ≥0 :=
  ((sh.nodeN state.O.n ⟨s.val, by omega⟩ -
    (parentTemplate state d sh s).code.e - 1).choose
      (q s) : ℝ≥0) /
    (sh.nodeN state.O.n ⟨s.val, by omega⟩).choose
      (q s)

/-- The per-challenge RBR error is stage-dependent and retains the exact
hypergeometric query fraction. -/
noncomputable def errorAt (i : (spec state d sh q).ChallengeIdx) : ℝ≥0 :=
  if slotOf d i.1 = 0 then batchBound (K := K)
  else if slotOf d i.1 = 10 then
    queryBound state d sh q (challengeStage state d sh q i)
  else pointBound state d sh (challengeStage state d sh q i)

theorem errorAt_batch (s : Fin d) :
    errorAt state d sh q (batchIndex state d sh q s) = batchBound (K := K) := by
  unfold errorAt
  have hs : slotOf d (batchIndex state d sh q s).1 = 0 :=
    stageRound_slot d s 0
  rw [hs]
  simp

theorem errorAt_point (s : Fin d) (j : Fin 4) :
    errorAt state d sh q (pointIndex state d sh q s j) = pointBound state d sh s := by
  have h0 : 2*j.val+2 ≠ 0 := by omega
  have h10 : 2*j.val+2 ≠ 10 := by have := j.isLt; omega
  unfold errorAt
  have hs : slotOf d (pointIndex state d sh q s j).1 = 2*j.val+2 :=
    stageRound_slot d s ⟨2*j.val+2, by omega⟩
  rw [hs]
  simp only [h0, h10, if_false, challengeStage_point]

theorem errorAt_query (s : Fin d) :
    errorAt state d sh q (queryIndex state d sh q s) = queryBound state d sh q s := by
  unfold errorAt
  have hs : slotOf d (queryIndex state d sh q s).1 = 10 := query_round d s
  rw [hs]
  simp only [show (10:ℕ) ≠ 0 by decide, if_false, if_true,
    challengeStage_query]

noncomputable def ε : ChIdx (fun _ : PUnit => spec state d sh q) term → ℝ≥0 :=
  fun c => errorAt state d sh q c.idx

/-- The exact `CausalRBRKnowledgeSound` local-count premise, proved for
every challenge and every adversarial prefix of the complete flat stream. -/
theorem local_count [hcert : Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)]
    (i : (spec state d sh q).ChallengeIdx)
    (tr : (spec state d sh q).Transcript i.1.castSucc) :
    Pr[ch ← (spec state d sh q).Challenge i :
      localEvent state d sh q i PUnit.unit tr ch] ≤
      ε state d sh q ⟨.here PUnit.unit, i⟩ := by
  obtain ⟨s, hb | hp | hq⟩ := challenge_cases state d sh q i
  · subst i
    simpa only [ε, errorAt_batch, batchBound,
      SwitchVariableFlatCausalEvents.localEvent,
      SwitchVariableFlatBatchLocal.batchEvent] using
      batch_local_count state d sh q s tr
  · obtain ⟨j, hj⟩ := hp
    subst i
    simpa only [ε, errorAt_point, pointBound,
      SwitchVariableFlatCausalEvents.localEvent,
      SwitchVariableFlatScalarLocal.pointEvent] using
      all_point_local_count state d sh q s j tr
  · subst i
    letI := SwitchVariableFlatReaders.challengeFintype state d sh q
    letI : Fintype ((spec state d sh q).Challenge
        ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩) :=
      SwitchVariableFlatReaders.challengeFintype state d sh q _
    letI : Nonempty ((spec state d sh q).Challenge
        ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩) := by
      letI : Nonempty (SwitchQuerySampler.SubsetOf
          (sh.nodeN state.O.n ⟨s.val, by omega⟩) (q s)) :=
        SwitchVariableFlatCompiler.subsetNonempty _ _ (hcert.out s)
      exact ⟨(Equiv.cast (query_type state d sh q s)).symm
        (Classical.choice (inferInstance : Nonempty _))⟩
    have hd : ((sh.nodeN state.O.n ⟨s.val, by omega⟩).choose
        (q s) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos
        (hcert.out s)).ne'
    change Pr[ch ← (spec state d sh q).Challenge (queryIndex state d sh q s) :
      localEvent state d sh q (queryIndex state d sh q s) PUnit.unit tr ch] ≤
        ↑(errorAt state d sh q (queryIndex state d sh q s))
    rw [errorAt_query]
    simpa only [queryBound, ENNReal.coe_div hd, ENNReal.coe_natCast,
      SwitchVariableFlatCausalEvents.localEvent,
      SwitchVariableFlatQueryLocal.queryEvent, queryIndex, P] using
      query_local_count state d sh q s (hcert.out s) tr

/-- Full causal RBR knowledge soundness for the arbitrary-depth physical
variable-query switch, with each prefix count evaluated on the previously
committed complete tables. -/
theorem causalRBR
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)]
    (hpos : 0 < d) :
    CausalRBRKnowledgeSound (SwitchVariableFlatCausal.publicRel state)
      (fun _ f =>
        (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f)
      (SwitchVariableFlatCausal.extractor state d sh q)
      (SwitchVariableFlatCausalEvents.stateFn state d sh q)
      (ε state d sh q) := by
  exact SwitchVariableFlatCausalEvents.causalRBR_of_local_counts.{0}
    (K := K) state d sh q hpos (ε state d sh q) (local_count.{0} (K := K) state d sh q)

end GordieHowe.Folding.SwitchVariableFlatAllCounts
