-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# A `max` fold over a list as the supremum over its elements

`List.foldr_max_eq_sup_toFinset`: folding `max (f b)` over a list of naturals from `0` is the
supremum of `f` over the list's elements; `List.le_foldr_max_of_mem`: every entry is at most the
fold. Definitions that must stay free of Mathlib
(`GordieHoweNative`) write a supremum as this fold.
-/

/-- **A `max` fold from `0` is the supremum over the list's elements.** -/
theorem List.foldr_max_eq_sup_toFinset {β : Type*} [DecidableEq β] (l : List β) (f : β → ℕ) :
    l.foldr (fun b a => max (f b) a) 0 = l.toFinset.sup f := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]

/-- **An entry of a list of naturals is at most its `max` fold from `0`.** -/
theorem List.le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
