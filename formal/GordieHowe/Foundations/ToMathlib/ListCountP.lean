-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.List.Count
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# A list with at most one entry satisfying a predicate

Candidate for upstreaming.
-/

/-- A list with at most one entry satisfying `p` has at most one index satisfying it. -/
theorem List.eq_of_countP_le_one {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.countP p ≤ 1 → ∀ {i j : Fin l.length}, p (l.get i) → p (l.get j) → i = j
  | [], _, i, _, _, _ => i.elim0
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _, _ => rfl
  | a :: t, h, ⟨0, _⟩, ⟨j + 1, hj⟩, ha, hb => by
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
    rw [List.countP_cons, if_pos ha] at h
    have h0 : t.countP p = 0 := by omega
    exact absurd hb (List.countP_eq_zero.mp h0 _ (List.getElem_mem _))
  | a :: t, h, ⟨i + 1, hi⟩, ⟨0, _⟩, ha, hb => by
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
    rw [List.countP_cons, if_pos hb] at h
    have h0 : t.countP p = 0 := by omega
    exact absurd ha (List.countP_eq_zero.mp h0 _ (List.getElem_mem _))
  | a :: t, h, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, ha, hb => by
    have ht : t.countP p ≤ 1 := Nat.le_trans ((List.sublist_cons_self a t).countP_le) h
    have := List.eq_of_countP_le_one ht (i := ⟨i, by simpa using hi⟩) (j := ⟨j, by simpa using hj⟩)
      (by simpa using ha) (by simpa using hb)
    simp only [Fin.mk.injEq] at this ⊢
    omega
