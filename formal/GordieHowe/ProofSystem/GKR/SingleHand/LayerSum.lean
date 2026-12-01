-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Layer

@[expose] public section

/-!
# The single-hand layer sums

The sum the rounds of a layer prove, `Σ_l q[l] W[l]` with the bound-hand table `q`
(`boundTable`), is the gates' weighted outputs plus the assertion weights times the assertion
errors (`sum_boundTable`): the error `assertErr k` is the product of the `k`-th assertion term,
and all vanish exactly when every assertion term's product does (`assertErr_eq_zero_iff`). The
sum of `q` against the monomial weights is the other-hand table's sum against the wires
(`sum_monomial_boundTable`).
-/

namespace GordieHowe.GKR.SingleHand

variable {F : Type} [Field F] [DecidableEq F] {G W T : ℕ}

/-! ### Assertion ranks -/

/-- **The error of the `k`-th assertion term**: its product (the terms of rank `k` among the
assertion terms). -/
def assertErr (Q : GKR.Layer F G W T) (w : Fin W → F) (k : Fin (assertCount Q)) : F :=
  ∑ t, if (Q t).coefficient = 0 ∧ assertRank Q t = k.val then GKR.Layer.product Q w t else 0

/-- An assertion term's rank is below the number of assertion terms. -/
theorem assertRank_lt (Q : GKR.Layer F G W T) (t : Fin T) (ht : (Q t).coefficient = 0) :
    assertRank Q t < assertCount Q := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ⟨t, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · simp [ht]
  · simp

/-- An earlier assertion term has a smaller rank. -/
theorem assertRank_lt_of_lt (Q : GKR.Layer F G W T) {i j : Fin T}
    (hi : (Q i).coefficient = 0) (hij : i < j) : assertRank Q i < assertRank Q j := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2⟩
  · simp [hi, hij]
  · simp

/-- Distinct assertion terms have distinct ranks. -/
theorem eq_of_assertRank_eq (Q : GKR.Layer F G W T) {i j : Fin T}
    (hi : (Q i).coefficient = 0) (hj : (Q j).coefficient = 0)
    (h : assertRank Q i = assertRank Q j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (assertRank_lt_of_lt Q hi hij).ne
  · exact hij
  · exact absurd h (assertRank_lt_of_lt Q hj hij).ne'

/-- **The assertion errors vanish exactly when every assertion term's product does.** -/
theorem assertErr_eq_zero_iff (Q : GKR.Layer F G W T) (w : Fin W → F) :
    (∀ k, assertErr Q w k = 0) ↔
      ∀ t, (Q t).coefficient = 0 → GKR.Layer.product Q w t = 0 := by
  constructor
  · intro h t ht
    have hk := h ⟨assertRank Q t, assertRank_lt Q t ht⟩
    rw [assertErr, Finset.sum_eq_single t] at hk
    · simpa [ht] using hk
    · intro t' _ ht'
      rw [ite_eq_right]
      exact fun hc => ht' (eq_of_assertRank_eq Q hc.1 ht hc.2)
    · simp
  · intro h k
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · exact h t ht.1
    · rfl

/-- **The assertion weights against the assertion errors**, term by term. -/
theorem sum_rho_assertErr (Q : GKR.Layer F G W T) (rho : Fin (assertCount Q) → F)
    (w : Fin W → F) :
    ∑ k, rho k * assertErr Q w k =
      ∑ t, if (Q t).coefficient = 0 then rhoAt rho (assertRank Q t) * GKR.Layer.product Q w t
        else 0 := by
  simp only [assertErr, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : (Q t).coefficient = 0
  · have hlt := assertRank_lt Q t ht
    rw [ite_eq_left ht, Finset.sum_eq_single ⟨assertRank Q t, hlt⟩]
    · rw [ite_eq_left ⟨ht, rfl⟩, rhoAt, dite_eq_left hlt]
    · intro k _ hk
      rw [ite_eq_right]
      exact fun hc => hk (Fin.ext hc.2.symm)
    · simp
  · rw [ite_eq_right ht]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hc => ht hc.1

/-! ### The layer sums -/

omit [DecidableEq F] in
/-- The bound hand times the other is the term's product. -/
theorem other_mul_bound (Q : GKR.Layer F G W T) (w : Fin W → F) (t : Fin T) :
    w (otherWire (Q t)) * w (boundWire (Q t)) = GKR.Layer.product Q w t := by
  unfold otherWire boundWire GKR.Layer.product
  split_ifs <;> ring

/-- **The bound-hand table against the wires** is the sum of the terms' coefficients times their
products. -/
theorem sum_boundTable_terms (Q : GKR.Layer F G W T) (a : Fin G → F)
    (rho : Fin (assertCount Q) → F) (w : Fin W → F) :
    ∑ l, boundTable Q a rho w l * w l =
      ∑ t, termCoeff Q a rho t * GKR.Layer.product Q w t := by
  simp only [boundTable, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (boundWire (Q t))]
  · rw [ite_eq_left rfl, mul_assoc, other_mul_bound]
  · intro l _ hl
    rw [ite_eq_right (Ne.symm hl), zero_mul]
  · simp

/-- **The sum the rounds of a layer prove**: the gates' weighted outputs plus the assertion
weights times the assertion errors. -/
theorem sum_boundTable {o b : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (a : Fin (2 ^ o) → F) (rho : Fin (assertCount Q) → F) (w : Fin (2 ^ b) → F) :
    ∑ l, boundTable Q a rho w l * w l =
      ∑ g, a g * GKR.Circuit.output Q w g + ∑ k, rho k * assertErr Q w k := by
  rw [sum_boundTable_terms, GKR.Circuit.output_weighted, sum_rho_assertErr, GKR.Layer.ordinary,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : (Q t).coefficient = 0
  · rw [termCoeff, ite_eq_left ht, ite_eq_left ht, ht]
    ring
  · rw [termCoeff, ite_eq_right ht, ite_eq_right ht]
    ring

/-- **The bound-hand table against the monomial weights** is the other-hand table against the
wires. -/
theorem sum_monomial_boundTable (Q : GKR.Layer F G W T) (a : Fin G → F)
    (rho : Fin (assertCount Q) → F) (w mm : Fin W → F) :
    ∑ l, mm l * boundTable Q a rho w l = ∑ r, otherTable Q a rho mm r * w r := by
  simp only [boundTable, otherTable, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (boundWire (Q t)), Finset.sum_eq_single (otherWire (Q t))]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · intro r _ hr
    rw [ite_eq_right (Ne.symm hr), zero_mul]
  · simp
  · intro l _ hl
    rw [ite_eq_right (Ne.symm hl), mul_zero]
  · simp

end GordieHowe.GKR.SingleHand
