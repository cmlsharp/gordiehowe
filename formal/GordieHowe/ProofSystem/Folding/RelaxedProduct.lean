-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Probability.ChallengeEvent
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Folding two relaxed product claims

For a product constraint `a * b - c = e`, all parent values and the claimed
cross term are fixed before the fold challenge is drawn. The cross term is
allowed to be arbitrary in the soundness theorem: a false parent residual
cannot be hidden by any preset cross term.
-/

namespace GordieHowe.Folding.RelaxedProduct

open Polynomial
open scoped Classical

variable {K : Type} [Field K]

/-- Affine interpolation of a committed scalar cell. -/
def interpolate (x₀ x₁ t : K) : K := (1 - t) * x₀ + t * x₁

/-- The claimed folded relaxed error. -/
def error (e₀ e₁ T t : K) : K :=
  interpolate e₀ e₁ t + t * (t - 1) * T

/-- Difference between the folded actual product residual and claimed error. -/
def discrepancy (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t : K) : K :=
  interpolate a₀ a₁ t * interpolate b₀ b₁ t -
    interpolate c₀ c₁ t - error e₀ e₁ T t

/-- The two parent discrepancies and the cross-term discrepancy give the
coefficients of the fold's degree-two residual. -/
theorem discrepancy_formula (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t : K) :
    discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t =
      (1 - t) * (a₀ * b₀ - c₀ - e₀) +
      t * (a₁ * b₁ - c₁ - e₁) +
      t * (t - 1) * ((a₁ - a₀) * (b₁ - b₀) - T) := by
  simp only [discrepancy, error, interpolate]
  ring

/-- At the first endpoint the folded check is exactly the first parent check. -/
theorem discrepancy_zero (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K) :
    discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T 0 = a₀ * b₀ - c₀ - e₀ := by
  simp [discrepancy, interpolate, error]

/-- At the second endpoint the folded check is exactly the second parent check. -/
theorem discrepancy_one (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K) :
    discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T 1 = a₁ * b₁ - c₁ - e₁ := by
  simp [discrepancy, interpolate, error]

/-- Honest parents and the true cross term pass at every challenge. -/
theorem complete (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ t : K)
    (h₀ : a₀ * b₀ - c₀ = e₀) (h₁ : a₁ * b₁ - c₁ = e₁) :
    discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁
      ((a₁ - a₀) * (b₁ - b₀)) t = 0 := by
  rw [discrepancy_formula]
  simp [h₀, h₁]

/-- The residual polynomial is determined before sampling the challenge. -/
noncomputable def residualPolynomial
    (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K) : K[X] :=
  let r₀ := a₀ * b₀ - c₀ - e₀
  let r₁ := a₁ * b₁ - c₁ - e₁
  let q := (a₁ - a₀) * (b₁ - b₀) - T
  C q * X ^ 2 + C (r₁ - r₀ - q) * X + C r₀

theorem eval_residualPolynomial (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t : K) :
    (residualPolynomial a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T).eval t =
      discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t := by
  rw [discrepancy_formula]
  simp [residualPolynomial]
  ring

theorem residualPolynomial_degree (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K) :
    (residualPolynomial a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T).natDegree ≤ 2 := by
  exact natDegree_quadratic_le

/-- Any false parent residual makes the polynomial nonzero, independently
of the preset cross-term claim. -/
theorem residualPolynomial_ne_zero (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K)
    (hbad : a₀ * b₀ - c₀ ≠ e₀ ∨ a₁ * b₁ - c₁ ≠ e₁) :
    residualPolynomial a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T ≠ 0 := by
  intro hzero
  have h₀ := congrArg (fun p : K[X] => p.eval 0) hzero
  have h₁ := congrArg (fun p : K[X] => p.eval 1) hzero
  rw [eval_residualPolynomial, discrepancy_zero] at h₀
  rw [eval_residualPolynomial, discrepancy_one] at h₁
  simp only [eval_zero] at h₀ h₁
  rcases hbad with hbad | hbad
  · exact hbad (sub_eq_zero.mp h₀)
  · exact hbad (sub_eq_zero.mp h₁)

/-- At most two values of a uniform field challenge accept a false parent
product claim, for any fixed claimed cross term. -/
theorem false_accept_count [Fintype K]
    (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : K)
    (hbad : a₀ * b₀ - c₀ ≠ e₀ ∨ a₁ * b₁ - c₁ ≠ e₁) :
    (Finset.univ.filter fun t : K =>
      discrepancy a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T t = 0).card ≤ 2 := by
  let p := residualPolynomial a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T
  have hp : p ≠ 0 := residualPolynomial_ne_zero _ _ _ _ _ _ _ _ _ hbad
  apply (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans
    (residualPolynomial_degree a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T)
  intro t ht
  apply (mem_roots hp).mpr
  change p.eval t = 0
  change (residualPolynomial a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T).eval t = 0
  rw [eval_residualPolynomial]
  exact (Finset.mem_filter.mp ht).2

/-- A vector of product gates shares one fold challenge. One incorrect
parent gate suffices for the same two-root bound, with arbitrary preset
cross-term values at every gate. -/
theorem vector_false_accept_count [Fintype K] {n : ℕ}
    (a₀ b₀ c₀ e₀ a₁ b₁ c₁ e₁ T : Fin n → K)
    (hbad : ∃ i, a₀ i * b₀ i - c₀ i ≠ e₀ i ∨
      a₁ i * b₁ i - c₁ i ≠ e₁ i) :
    (Finset.univ.filter fun t : K => ∀ i : Fin n,
      discrepancy (a₀ i) (b₀ i) (c₀ i) (e₀ i)
        (a₁ i) (b₁ i) (c₁ i) (e₁ i) (T i) t = 0).card ≤ 2 := by
  obtain ⟨i, hi⟩ := hbad
  apply (Finset.card_le_card ?_).trans
    (false_accept_count (a₀ i) (b₀ i) (c₀ i) (e₀ i)
      (a₁ i) (b₁ i) (c₁ i) (e₁ i) (T i) hi)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht i

end GordieHowe.Folding.RelaxedProduct
