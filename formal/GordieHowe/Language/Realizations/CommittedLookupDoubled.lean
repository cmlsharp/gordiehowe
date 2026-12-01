-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.CommittedLookupPair

public section

/-!
# Doubled gadgets of one phase: the pair event and a sum of squares

A doubled gadget checks its identity at two challenges `i g ≠ j g` of one phase's challenge tuple
`c : ∀ k, X k`. The phase's bad event is that some doubled gadget `g` with violated data passes at
both of its challenges.

- `probUniform_exists_pair_le`: with marginal bounds `ε g` at each copy, the event has probability
  at most `Σ_g ε_g²`.
- `sum_map_sq_le_sq_sum`: a sum of squares of nonnegative terms is at most the square of the sum.
-/

namespace GordieHowe

open IOP
open scoped NNReal ENNReal

namespace Range

/-- **A sum of squares is at most the square of the sum**, for nonnegative terms. -/
theorem sum_map_sq_le_sq_sum (ns : List ℕ) (D : ℝ≥0) :
    (ns.map fun n : ℕ => ((n : ℝ≥0) / D) ^ 2).sum ≤ ((ns.sum : ℝ≥0) / D) ^ 2 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.sum_cons, Nat.cast_add, add_div]
    calc ((n : ℝ≥0) / D) ^ 2 + (ns.map fun n : ℕ => ((n : ℝ≥0) / D) ^ 2).sum
        ≤ ((n : ℝ≥0) / D) ^ 2 + ((ns.sum : ℝ≥0) / D) ^ 2 := add_le_add le_rfl ih
      _ ≤ ((n : ℝ≥0) / D + (ns.sum : ℝ≥0) / D) ^ 2 := by
        rw [add_sq]
        exact add_le_add le_self_add le_rfl

end Range

/-- **Some doubled gadget passes at both copies**: for gadgets `l` whose copies are the distinct
challenges `i g ≠ j g` of a uniform tuple, with marginal bounds `ε g` at each copy, the
probability that some `g ∈ l` has both copies' events is at most `Σ_g ε_g²`
(`probUniform_pi_and_le` and the union bound). -/
theorem probUniform_exists_pair_le {ι G : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] {i j : G → ι} (hij : ∀ g, i g ≠ j g)
    (E₁ : ∀ g, X (i g) → Prop) (E₂ : ∀ g, X (j g) → Prop) (ε : G → ℝ≥0) (l : List G)
    (h₁ : ∀ g ∈ l, Pr[x ← X (i g) : E₁ g x] ≤ ε g) (h₂ : ∀ g ∈ l, Pr[x ← X (j g) : E₂ g x] ≤ ε g) :
    Pr[c ← (∀ k, X k) : ∃ g ∈ l, E₁ g (c (i g)) ∧ E₂ g (c (j g))] ≤
      (((l.map fun g => ε g ^ 2).sum : ℝ≥0) : ℝ≥0∞) := by
  classical
  induction l with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, List.map_nil, List.sum_nil]
    rw [← card_le_iff_probUniform_le]
    simp
  | cons g l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    refine probUniform_or_le_add ?_ (ih (fun g' hg' => h₁ g' (List.mem_cons_of_mem _ hg'))
      fun g' hg' => h₂ g' (List.mem_cons_of_mem _ hg'))
    rw [sq]
    exact probUniform_pi_and_le (hij g) (h₁ g List.mem_cons_self) (h₂ g List.mem_cons_self)

end GordieHowe
