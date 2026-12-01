-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Padded tables

A table of `d` entries extended by zeros to `2^m` entries (`CoordSumcheck.zeroExtend`), the tables
of the coordinate sumcheck and of the evaluation test's cube.
-/

namespace GordieHowe.CoordSumcheck

variable {α : Type} [Zero α] {d : ℕ}

variable (m : ℕ) in
/-- **A table zero-extended to the padded index**: entry `b` is `t b` for `b < d`, and `0` from
`d` to `2^m`. -/
def zeroExtend (t : Fin d → α) (b : Fin (2 ^ m)) : α :=
  if h : b.val < d then t ⟨b, h⟩ else 0

variable {m : ℕ}

/-- The zero extension below `d` is the table. -/
theorem zeroExtend_of_lt (t : Fin d → α) {b : Fin (2 ^ m)} (h : b.val < d) :
    zeroExtend m t b = t ⟨b, h⟩ :=
  dite_eq_left h

/-- The zero extension from `d` on is `0`. -/
theorem zeroExtend_of_le (t : Fin d → α) {b : Fin (2 ^ m)} (h : d ≤ b.val) :
    zeroExtend m t b = 0 :=
  dite_eq_right (Nat.not_lt.mpr h)

/-- **A full table is not padded**: at `d = 2^m` the zero extension is the table. -/
@[simp] theorem zeroExtend_self (t : Fin (2 ^ m) → α) (b : Fin (2 ^ m)) : zeroExtend m t b = t b :=
  dite_eq_left b.isLt

/-- **A zero-preserving map commutes with the zero extension.** -/
theorem map_zeroExtend {β : Type} [Zero β] (f : α → β) (hf : f 0 = 0) (t : Fin d → α)
    (b : Fin (2 ^ m)) : f (zeroExtend m t b) = zeroExtend m (fun j => f (t j)) b := by
  by_cases h : b.val < d
  · rw [zeroExtend_of_lt _ h, zeroExtend_of_lt _ h]
  · rw [zeroExtend_of_le _ (Nat.le_of_not_lt h), zeroExtend_of_le _ (Nat.le_of_not_lt h), hf]

/-- **A property of `0` and of the entry at `b` holds of the zero extension at `b`.** -/
theorem zeroExtend_induction {p : α → Prop} {t : Fin d → α} {b : Fin (2 ^ m)} (h0 : p 0)
    (ht : ∀ j : Fin d, (j : ℕ) = b → p (t j)) : p (zeroExtend m t b) := by
  by_cases h : b.val < d
  · rw [zeroExtend_of_lt _ h]
    exact ht _ rfl
  · rw [zeroExtend_of_le _ (Nat.le_of_not_lt h)]
    exact h0

/-- **A nonzero entry of the zero extension is an entry of the table.** -/
theorem exists_of_zeroExtend_ne_zero {t : Fin d → α} {b : Fin (2 ^ m)}
    (h : zeroExtend m t b ≠ 0) : ∃ j : Fin d, (j : ℕ) = b ∧ t j ≠ 0 := by
  by_cases hb : b.val < d
  · rw [zeroExtend_of_lt t hb] at h
    exact ⟨⟨b, hb⟩, rfl, h⟩
  · exact absurd (zeroExtend_of_le t (Nat.le_of_not_lt hb)) h

/-- **A sum against a zero-extended table** is the sum over the table's entries. -/
theorem sum_mul_zeroExtend {K : Type} [CommSemiring K] {d ν : ℕ} (hd : d ≤ 2 ^ ν)
    (g : Fin (2 ^ ν) → K) (t : Fin d → K) :
    ∑ b : Fin (2 ^ ν), g b * zeroExtend ν t b =
      ∑ m : Fin d, g (Fin.castLE hd m) * t m := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.castLEEmb_apply, zeroExtend_of_lt _ (show (Fin.castLE hd m).val < d from
      m.isLt)]
    rfl
  · intro b _ hb
    have : ¬ b.val < d := fun h => hb (Finset.mem_map.mpr ⟨⟨b.val, h⟩, Finset.mem_univ _, rfl⟩)
    rw [zeroExtend_of_le _ (Nat.le_of_not_lt this), mul_zero]

end GordieHowe.CoordSumcheck
