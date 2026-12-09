-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatAllCounts

@[expose] public section

/-!
# Coordinate-specific switch errors

At successive fold points there are eight, four, two and one remaining
pairs of rows. The ledger charges fifteen times the number of columns
over one stage, plus the batching, sumcheck and subset-sampling terms.
-/

namespace GordieHowe.Folding.SwitchFlatSharpCounts

open IOP SwitchChain SwitchFlatSchedule SwitchFlatRead SwitchFlatEventDecomp SwitchFlatAllCounts
  SwitchFlatScalarCounts SwitchFlatCausalEvents
open scoped NNReal

variable {K : Type} [Field K] [Fintype K] (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)

def coordinate (i : (spec s d sh).ChallengeIdx) : Fin 4 := ⟨min ((slotOf d i.1 - 2) / 2) 3,by omega⟩

theorem coordinate_point (stage : Fin d) (j : Fin 4) :
    coordinate s d sh (pointIndex s d sh stage j) = j := by
  apply Fin.ext
  change min ((slotOf d (stageRound d stage ⟨2*j.val+2,by omega⟩) - 2) / 2) 3 = j.val
  rw [stageRound_slot]
  simp only [Fin.val_mk]
  omega

noncomputable def scalar (stage : Fin d) (j : Fin 4) : ℝ≥0 :=
  2/Fintype.card K + ((pairsAt j * sh.nodeN s.O.n ⟨stage.val,by omega⟩ : ℕ) : ℝ≥0)/Fintype.card K

noncomputable def error (i : (spec s d sh).ChallengeIdx) : ℝ≥0 :=
  if slotOf d i.1 = 0 ∨ slotOf d i.1 = 10 then errorAt s d sh i
  else scalar s d sh (challengeStage s d sh i) (coordinate s d sh i)

theorem count (i : (spec s d sh).ChallengeIdx) (past : (spec s d sh).Transcript i.1.castSucc) :
    Pr[ch ← (spec s d sh).Challenge i : localEvent s d sh i PUnit.unit past ch] ≤ error s d sh i := by
  obtain ⟨stage,h | ⟨j,h⟩ | h⟩ := challenge_cases s d sh i
  · subst i
    have hs : slotOf d (batchIndex s d sh stage).1 = 0 := stageRound_slot d stage 0
    simpa only [error,ite_eq_left (Or.inl hs),ε] using local_count s d sh (batchIndex s d sh stage) past
  · subst i
    have hs : slotOf d (pointIndex s d sh stage j).1 = 2*j.val+2 := stageRound_slot d stage _
    have hn : ¬(slotOf d (pointIndex s d sh stage j).1 = 0 ∨
        slotOf d (pointIndex s d sh stage j).1 = 10) := by rw [hs]; omega
    simpa only [error,ite_eq_right hn,coordinate_point,challengeStage_point,scalar] using
      SwitchFlatScalarLocal.all_point_local_count_at s d sh stage j past
  · subst i
    have hs : slotOf d (queryIndex s d sh stage).1 = 10 := query_round d stage
    simpa only [error,ite_eq_left (Or.inr hs),ε] using local_count s d sh (queryIndex s d sh stage) past

end GordieHowe.Folding.SwitchFlatSharpCounts
