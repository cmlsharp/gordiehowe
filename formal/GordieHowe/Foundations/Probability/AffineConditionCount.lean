-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Affine conditions on fresh weights

A counting bound for product types: a set of tuples whose every line in coordinate `i` meets it
in at most `a · |β i|` points has at most `a · |∀ j, β j|` elements
(`IOP.card_le_of_card_update_le`). An affine condition `c + Σ_s v_s e_s = 0` with a nonzero
coefficient holds for at most `1/|F|` of the weight vectors `v` (`card_affine_le`).
-/

namespace GordieHowe

open scoped NNReal

namespace IOP

open Finset in
/-- A counting bound for product types. If for every tuple `f`, at most `a · |β i|`
values `c` put `Function.update f i c` into `A`, then `A` has at most
`a · |∀ j, β j|` elements. The statement is about Mathlib objects only and is a
candidate for `PQ/ToMathlib`. -/
theorem card_le_of_card_update_le {ι : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] (i : ι) {A : Finset (∀ j, β j)} {a : ℝ≥0}
    (h : ∀ f, (#{c | Function.update f i c ∈ A} : ℝ≥0) ≤ a * Fintype.card (β i)) :
    (#A : ℝ≥0) ≤ a * Fintype.card (∀ j, β j) := by
  let r : (∀ j, β j) → ∀ j : {j // j ≠ i}, β j := fun f j => f j
  rw [card_eq_sum_card_fiberwise (f := r) (t := univ) (by simp)]
  push_cast
  have hfib : ∀ g, (#{f ∈ A | r f = g} : ℝ≥0) ≤ a * Fintype.card (β i) := by
    intro g
    rcases ({f ∈ A | r f = g} : Finset _).eq_empty_or_nonempty with he | ⟨f₀, hf₀⟩
    · simp [he]
    · rw [mem_filter] at hf₀
      refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun f => f i) ?_ ?_)) (h f₀)
      · intro f hf
        rw [coe_filter, Set.mem_ofPred_eq] at hf
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        convert hf.1 using 1
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          exact congrFun (hf₀.2.trans hf.2.symm) ⟨j, hj⟩
      · intro f hf f' hf' heq
        rw [coe_filter, Set.mem_ofPred_eq] at hf hf'
        funext j
        by_cases hj : j = i
        · subst hj
          exact heq
        · exact congrFun (hf.2.trans hf'.2.symm) ⟨j, hj⟩
  calc ∑ g, (#{f ∈ A | r f = g} : ℝ≥0) ≤ ∑ _g : (∀ j : {j // j ≠ i}, β j), a * Fintype.card (β i) :=
        sum_le_sum fun g _ => hfib g
    _ = a * Fintype.card (∀ j, β j) := by
      rw [sum_const, card_univ, Fintype.card_congr (Equiv.piSplitAt i β), Fintype.card_prod]
      push_cast
      rw [nsmul_eq_mul]
      ring

open Finset in
/-- **A counting bound for product types at two coordinates.** If for every tuple `f`, at most
`a · |β i| · |β i'|` pairs `(c, c')` put `f` updated at `i` to `c` and at `i' ≠ i` to `c'` into
`A`, then `A` has at most `a · |∀ j, β j|` elements. -/
theorem card_le_of_card_update₂_le {ι : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*}
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] {i i' : ι} (hne : i ≠ i')
    {A : Finset (∀ j, β j)} {a : ℝ≥0}
    (h : ∀ f, (#{c : β i × β i' | Function.update (Function.update f i c.1) i' c.2 ∈ A} : ℝ≥0) ≤
      a * (Fintype.card (β i) * Fintype.card (β i'))) :
    (#A : ℝ≥0) ≤ a * Fintype.card (∀ j, β j) := by
  classical
  let r : (∀ j, β j) → ∀ j : {j // j ≠ i ∧ j ≠ i'}, β j := fun f j => f j
  rw [card_eq_sum_card_fiberwise (f := r) (t := univ) (by simp)]
  push_cast
  have hfib : ∀ g, (#{f ∈ A | r f = g} : ℝ≥0) ≤
      a * (Fintype.card (β i) * Fintype.card (β i')) := by
    intro g
    rcases ({f ∈ A | r f = g} : Finset _).eq_empty_or_nonempty with he | ⟨f₀, hf₀⟩
    · simp [he]
    · rw [mem_filter] at hf₀
      refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun f => (f i, f i')) ?_ ?_))
        (h f₀)
      · intro f hf
        rw [coe_filter, Set.mem_ofPred_eq] at hf
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        convert hf.1 using 1
        funext j
        by_cases hj' : j = i'
        · subst hj'
          simp
        · rw [Function.update_of_ne hj']
          by_cases hj : j = i
          · subst hj
            simp
          · rw [Function.update_of_ne hj]
            exact congrFun (hf₀.2.trans hf.2.symm) ⟨j, hj, hj'⟩
      · intro f hf f' hf' heq
        rw [coe_filter, Set.mem_ofPred_eq] at hf hf'
        simp only [Prod.mk.injEq] at heq
        funext j
        by_cases hj : j = i
        · subst hj
          exact heq.1
        · by_cases hj' : j = i'
          · subst hj'
            exact heq.2
          · exact congrFun (hf.2.trans hf'.2.symm) ⟨j, hj, hj'⟩
  have hcard : Fintype.card (∀ j, β j) = Fintype.card (β i) * Fintype.card (β i') *
      Fintype.card (∀ j : {j // j ≠ i ∧ j ≠ i'}, β j) := by
    simp only [Fintype.card_pi]
    rw [← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ i'⟩), ← mul_assoc]
    congr 1
    exact Finset.prod_subtype _ (fun j => by simp [and_comm]) _
  calc ∑ g, (#{f ∈ A | r f = g} : ℝ≥0) ≤ ∑ _g : (∀ j : {j // j ≠ i ∧ j ≠ i'}, β j),
          a * (Fintype.card (β i) * Fintype.card (β i')) :=
        sum_le_sum fun g _ => hfib g
    _ = a * Fintype.card (∀ j, β j) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
      push_cast
      ring

end IOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **An affine condition with a nonzero coefficient** holds for at most `1/|F|` of the weight
vectors: `c + Σ_s v_s e_s = 0` fixes the coordinate `k₀` with `e k₀ ≠ 0` given the others. -/
theorem card_affine_le {σ : Type} [Fintype σ] [DecidableEq σ] (c : F) (e : σ → F) (k₀ : σ)
    (hk : e k₀ ≠ 0) :
    ((Finset.univ.filter fun v : σ → F => c + ∑ s, v s * e s = 0).card : ℝ≥0) ≤
      (1 / Fintype.card F : ℝ≥0) * Fintype.card (σ → F) := by
  refine IOP.card_le_of_card_update_le k₀ fun f => ?_
  have hF : (Fintype.card F : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [one_div, inv_mul_cancel₀ hF, ← Nat.cast_one, Nat.cast_le]
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  rw [Finset.mem_filter, Finset.mem_filter] at hx hy
  have hdiff : (c + ∑ s, Function.update f k₀ x s * e s) -
      (c + ∑ s, Function.update f k₀ y s * e s) = (x - y) * e k₀ := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
    · simp only [Function.update_self]
      ring
    · intro s _ hs
      simp only [Function.update_of_ne hs, sub_self]
    · simp
  rw [hx.2.2, hy.2.2, sub_self] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_right hk)

end GordieHowe
