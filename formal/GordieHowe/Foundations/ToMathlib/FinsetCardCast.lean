-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

/-!
# Counting along a cast

A bound on the values of a finite type satisfying a predicate, transported to a type equal to it:
the count of a challenge round whose type is stated through an equation of types.
-/

namespace GordieHowe

open scoped NNReal

/-- **A count transported along an equality of types**: the values of `α` satisfying `Q` read as
values of `β` satisfying `P` are at most an `ε` fraction when those of `P` are. -/
theorem card_filter_le_of_cast {α β : Type} [Fintype α] [Fintype β] (h : α = β) (Q : α → Prop)
    [DecidablePred Q] (P : β → Prop) [DecidablePred P] (hQP : ∀ x, Q x → P (cast h x))
    {ε : ℝ≥0} (hP : ((Finset.univ.filter P).card : ℝ≥0) ≤ ε * Fintype.card β) :
    ((Finset.univ.filter Q).card : ℝ≥0) ≤ ε * Fintype.card α := by
  refine le_trans (Nat.cast_le.mpr ?_) (hP.trans_eq (by rw [Fintype.card_congr (Equiv.cast h)]))
  calc (Finset.univ.filter Q).card = ((Finset.univ.filter Q).map (Equiv.cast h).toEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter P).card := Finset.card_le_card fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQP x (Finset.mem_filter.mp hx).2⟩

end GordieHowe
