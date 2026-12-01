-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Decode
public import GordieHowe.ProofSystem.Ligero.Tableau

@[expose] public section

/-!
# The constraint residuals of the polynomial opening test

The linear constraints of a tableau (`Ligero.Tableau.LinearSystem`, coefficients at the witness
nodes) on row polynomials `fs` leave one residual per constraint (`residual`); the constraints
hold exactly when every residual vanishes (`holds_iff_residual`).

**Statement L.** For rows `fs` violating some constraint, the batchings `α` with
`Σ_l α_l · residual_l + c = 0` form one affine hyperplane, at most a `1 / |F|` fraction
(`card_alphaBadOffset_mul_le`).
-/

namespace GordieHowe.PolyTest

open Polynomial
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)

variable {F : Type} [Field F] {N R nL : ℕ} {C : RSCode F N}
  (P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C)
  (L : Ligero.Tableau.LinearSystem (nL := nL) C P)

/-- **The residual of constraint `l`** on row polynomials `fs`: the sum of its polynomial over the
witness nodes minus its target. -/
noncomputable def residual (fs : Fin (R + 1) → F[X]) (l : Fin nL) : F :=
  Ligero.Tableau.dotCheck C P (Ligero.Tableau.dotPolynomials C P L fs l) - L.target l

/-- **Statement L with an offset**: the batchings `α` with `Σ_l α_l · residual_l + c = 0` while some
constraint fails are at most one in `|F|`. -/
theorem card_alphaBadOffset_mul_le [Fintype F] [DecidableEq F] (fs : Fin (R + 1) → F[X]) (c : F) :
    (Finset.univ.filter fun α : Fin nL → F =>
        (∃ l, residual P L fs l ≠ 0) ∧ ∑ l, α l * residual P L fs l + c = 0).card *
      Fintype.card F ≤ Fintype.card F ^ nL := by
  by_cases hres : ∃ l, residual P L fs l ≠ 0
  · have hρ : residual P L fs ≠ 0 := fun h => by
      obtain ⟨l, hl⟩ := hres
      exact hl (congrFun h l)
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
      (card_filter_dot_eq_mul_le hρ (-c))
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    exact eq_neg_of_add_eq_zero_left hα.2
  · rw [Finset.filter_false_of_mem fun α _ h => hres h.1]
    simp


/-- **The constraints hold exactly when every residual vanishes** (no product triples). -/
theorem holds_iff_residual (fs : Fin (R + 1) → F[X]) :
    Ligero.Tableau.Holds C P L fs ↔ ∀ l, residual P L fs l = 0 := by
  simp only [Ligero.Tableau.Holds, Ligero.MaskedConstraintFamily.Claim, residual, sub_eq_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ q => q.elim0⟩⟩


end GordieHowe.PolyTest
