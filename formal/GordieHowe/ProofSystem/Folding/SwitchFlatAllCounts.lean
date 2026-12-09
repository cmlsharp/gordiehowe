-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatScalarLocal
public import GordieHowe.ProofSystem.Folding.SwitchFlatROMHandoff

@[expose] public section

/-!
# Complete causal challenge classification for the flat switch

Every verifier challenge in the pinned 11-round stride is one batch
vector, one of four field scalars, or the final exact-size query. All
three classes have now been counted on fixed full committed tables.
-/

namespace GordieHowe.Folding.SwitchFlatAllCounts

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatRead
open GordieHowe.Folding.SwitchFlatEventDecomp
open GordieHowe.Folding.SwitchFlatScalarLocal
open GordieHowe.Folding.SwitchFlatLocalCounts
open GordieHowe.Folding.SwitchFlatCausalEvents
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchFlatCausal
open GordieHowe.Folding.SwitchFlatCausalEvents
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

theorem challenge_ne_zero (i : (spec state d sh).ChallengeIdx) :
    i.1.val ≠ 0 := by
  intro hz
  have hd := i.2
  have he : i.1 = 0 := Fin.ext hz
  rw [he] at hd
  simp [spec] at hd

theorem challenge_cases (i : (spec state d sh).ChallengeIdx) :
    ∃ s : Fin d,
      i = batchIndex state d sh s ∨
      (∃ j : Fin 4, i = pointIndex state d sh s j) ∨
      i = queryIndex state d sh s := by
  have hi0 := challenge_ne_zero state d sh i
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
    have hp : (spec state d sh).dir i.1 = .P_to_V := by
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

def challengeStage (i : (spec state d sh).ChallengeIdx) : Fin d :=
  ⟨stageOf d i.1,
    stageOf_lt d i.1 (challenge_ne_zero state d sh i)⟩

theorem challengeStage_batch (s : Fin d) :
    challengeStage state d sh (batchIndex state d sh s) = s := by
  apply Fin.ext
  exact stageRound_stage d s 0

theorem challengeStage_point (s : Fin d) (j : Fin 4) :
    challengeStage state d sh (pointIndex state d sh s j) = s := by
  apply Fin.ext
  exact stageRound_stage d s ⟨2*j.val+2, by omega⟩

theorem challengeStage_query (s : Fin d) :
    challengeStage state d sh (queryIndex state d sh s) = s := by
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
      (min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩)) : ℝ≥0) /
    (sh.nodeN state.O.n ⟨s.val, by omega⟩).choose
      (min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩))

/-- The per-challenge RBR error is stage-dependent and retains the exact
hypergeometric query fraction. -/
noncomputable def errorAt (i : (spec state d sh).ChallengeIdx) : ℝ≥0 :=
  if slotOf d i.1 = 0 then batchBound (K := K)
  else if slotOf d i.1 = 10 then
    queryBound state d sh (challengeStage state d sh i)
  else pointBound state d sh (challengeStage state d sh i)

theorem errorAt_batch (s : Fin d) :
    errorAt state d sh (batchIndex state d sh s) = batchBound (K := K) := by
  unfold errorAt
  have hs : slotOf d (batchIndex state d sh s).1 = 0 :=
    stageRound_slot d s 0
  rw [hs]
  simp

theorem errorAt_point (s : Fin d) (j : Fin 4) :
    errorAt state d sh (pointIndex state d sh s j) = pointBound state d sh s := by
  have h0 : 2*j.val+2 ≠ 0 := by omega
  have h10 : 2*j.val+2 ≠ 10 := by have := j.isLt; omega
  unfold errorAt
  have hs : slotOf d (pointIndex state d sh s j).1 = 2*j.val+2 :=
    stageRound_slot d s ⟨2*j.val+2, by omega⟩
  rw [hs]
  simp only [h0, h10, if_false, challengeStage_point]

theorem errorAt_query (s : Fin d) :
    errorAt state d sh (queryIndex state d sh s) = queryBound state d sh s := by
  unfold errorAt
  have hs : slotOf d (queryIndex state d sh s).1 = 10 := query_round d s
  rw [hs]
  simp only [show (10:ℕ) ≠ 0 by decide, if_false, if_true,
    challengeStage_query]

noncomputable def ε : ChIdx (fun _ : PUnit => spec state d sh) term → ℝ≥0 :=
  fun c => errorAt state d sh c.idx

/-- The exact `CausalRBRKnowledgeSound` local-count premise, proved for
every challenge and every adversarial prefix of the complete flat stream. -/
theorem local_count (i : (spec state d sh).ChallengeIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge i :
      localEvent state d sh i PUnit.unit tr ch] ≤
      ε state d sh ⟨.here PUnit.unit, i⟩ := by
  obtain ⟨s, hb | hp | hq⟩ := challenge_cases state d sh i
  · subst i
    simpa only [ε, errorAt_batch, batchBound] using
      all_batch_local_count state d sh s tr
  · obtain ⟨j, hj⟩ := hp
    subst i
    simpa only [ε, errorAt_point, pointBound] using
      all_point_local_count state d sh s j tr
  · subst i
    have hd : ((sh.nodeN state.O.n ⟨s.val, by omega⟩).choose
        (min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩)) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos
        (min_le_right 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩))).ne'
    simpa only [ε, errorAt_query, queryBound, ENNReal.coe_div hd,
      ENNReal.coe_natCast] using
      all_query_local_count state d sh s tr

/-- Full causal RBR knowledge soundness of the arbitrary-depth physical
flat switch, derived from the actual transcript-local finite counts. -/
theorem causalRBR [DecidableEq K] (hpos : 0 < d) :
    CausalRBRKnowledgeSound (SwitchFlatCausal.publicRel state)
      (fun _ f => (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f)
      (SwitchFlatCausal.extractor state d sh)
      (SwitchFlatCausalEvents.stateFn state d sh)
      (ε state d sh) := by
  exact causalRBR_of_local_counts.{0} (K := K) state d sh hpos (ε state d sh)
    (local_count.{0} (K := K) state d sh)

end GordieHowe.Folding.SwitchFlatAllCounts
