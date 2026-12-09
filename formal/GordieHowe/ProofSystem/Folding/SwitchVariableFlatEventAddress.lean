-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatEventDecomp

@[expose] public section

/-! # Unique variable-q challenge addresses and event classification -/

namespace GordieHowe.Folding.SwitchVariableFlatEventAddress

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchFlatRead (stageRound)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead (batchIndex pointIndex)
open GordieHowe.Folding.SwitchVariableFlatEventDecomp
open GordieHowe.Folding.SwitchVariableFlatBadEvents
open GordieHowe.Folding.SwitchVariableFlatStageTransport

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

theorem batchIndex_injective {s t : Fin d}
    (h : batchIndex state d sh q s = batchIndex state d sh q t) : s = t := by
  have hv := congrArg (fun i => i.1.val) h
  apply Fin.ext
  dsimp [batchIndex, stageRound] at hv
  omega

theorem batchIndex_ne_pointIndex (s t : Fin d) (j : Fin 4) :
    batchIndex state d sh q s ≠ pointIndex state d sh q t j := by
  intro h
  have hv := congrArg (fun i => i.1.val) h
  dsimp [batchIndex, pointIndex, stageRound] at hv
  omega

theorem batchIndex_ne_queryIndex (s t : Fin d) :
    batchIndex state d sh q s ≠ queryIndex state d sh q t := by
  intro h
  have hv := congrArg (fun i => i.1.val) h
  dsimp [batchIndex, queryIndex, stageRound] at hv
  omega

theorem pointIndex_injective {s t : Fin d} {j k : Fin 4}
    (h : pointIndex state d sh q s j = pointIndex state d sh q t k) :
    s = t ∧ j = k := by
  have hv := congrArg (fun i => i.1.val) h
  dsimp [pointIndex, stageRound] at hv
  have hs : s = t := Fin.ext (by omega)
  subst t
  exact ⟨rfl, Fin.ext (by omega)⟩

theorem pointIndex_ne_queryIndex (s t : Fin d) (j : Fin 4) :
    pointIndex state d sh q s j ≠ queryIndex state d sh q t := by
  intro h
  have hv := congrArg (fun i => i.1.val) h
  dsimp [pointIndex, queryIndex, stageRound] at hv
  omega

theorem queryIndex_injective {s t : Fin d}
    (h : queryIndex state d sh q s = queryIndex state d sh q t) : s = t := by
  have hv := congrArg (fun i => i.1.val) h
  apply Fin.ext
  dsimp [queryIndex, stageRound] at hv
  omega

/-- A batch address has only the batch exception on its own fixed parent
table. No scalar or query event can alias it. -/
theorem eventAt_batch_iff (f : FullTr
    (fun _ : PUnit => spec state d sh q) term) (s : Fin d) :
    eventAt state d sh q f (batchIndex state d sh q s) ↔
      (stepAt state d sh q f s (claimsOf state d sh q f s)).BatchError := by
  constructor
  · intro h
    rcases h with ⟨t, ht, hb⟩ | ⟨t, j, ht, _⟩ | ⟨t, j, ht, _⟩ | ⟨t, ht, _⟩
    · have hs := batchIndex_injective state d sh q ht
      subst t
      exact hb
    · exact False.elim (batchIndex_ne_pointIndex state d sh q s t j ht)
    · exact False.elim (batchIndex_ne_pointIndex state d sh q s t j ht)
    · exact False.elim (batchIndex_ne_queryIndex state d sh q s t ht)
  · intro hb
    exact Or.inl ⟨s, rfl, hb⟩

theorem eventAt_point_iff (f : FullTr
    (fun _ : PUnit => spec state d sh q) term) (s : Fin d) (j : Fin 4) :
    eventAt state d sh q f (pointIndex state d sh q s j) ↔
      roundBad (stepAt state d sh q f s (claimsOf state d sh q f s)) j ∨
      flipAt state d sh q f s j := by
  constructor
  · intro h
    rcases h with ⟨t, ht, _⟩ | ⟨t, k, ht, hb⟩ | ⟨t, k, ht, hf⟩ | ⟨t, ht, _⟩
    · exact False.elim (batchIndex_ne_pointIndex state d sh q t s j ht.symm)
    · obtain ⟨rfl, rfl⟩ := pointIndex_injective state d sh q ht
      exact Or.inl hb
    · obtain ⟨rfl, rfl⟩ := pointIndex_injective state d sh q ht
      exact Or.inr hf
    · exact False.elim (pointIndex_ne_queryIndex state d sh q s t j ht)
  · rintro (hb | hf)
    · exact Or.inr (Or.inl ⟨s, j, rfl, hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, j, rfl, hf⟩))

theorem eventAt_query_iff (f : FullTr
    (fun _ : PUnit => spec state d sh q) term) (s : Fin d) :
    eventAt state d sh q f (queryIndex state d sh q s) ↔
      (stepAt state d sh q f s (claimsOf state d sh q f s)).QueryError := by
  constructor
  · intro h
    rcases h with ⟨t, ht, _⟩ | ⟨t, j, ht, _⟩ | ⟨t, j, ht, _⟩ | ⟨t, ht, hq⟩
    · exact False.elim (batchIndex_ne_queryIndex state d sh q t s ht.symm)
    · exact False.elim (pointIndex_ne_queryIndex state d sh q t s j ht.symm)
    · exact False.elim (pointIndex_ne_queryIndex state d sh q t s j ht.symm)
    · have hs := queryIndex_injective state d sh q ht
      subst t
      exact hq
  · intro hq
    exact Or.inr (Or.inr (Or.inr ⟨s, rfl, hq⟩))

end GordieHowe.Folding.SwitchVariableFlatEventAddress
