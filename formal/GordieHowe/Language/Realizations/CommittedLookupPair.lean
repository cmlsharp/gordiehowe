-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.CommittedLookup
public import GordieHowe.Foundations.Probability.UniformProduct

public section

/-!
# The weighted LogUp identity at two independent points

- `Range.weightedArgument_pair_prob_le`: under the hypotheses of `Range.weightedArgument_prob_le`,
  the weighted identity holds at both points of a uniform pair of challenges outside `U` with
  probability at most the square of the single-point bound `(N + T − 1)/(|F| − |U|)`.
- `Range.sq_div_card_sub_le`: the square of `N/(K − U)` is at most `1/K` when `N² + 2U ≤ K`.
-/

namespace GordieHowe

open IOP
open scoped NNReal ENNReal

namespace Range

/-- **The weighted identity at two independent points**: for a table `tbl`, a set `U` containing
its rows, needles fewer than the characteristic one of which is not a row, and any counts `m`, the
weighted identity holds at both coordinates of a uniform pair of challenges outside `U` with
probability at most `((N + T − 1)/(|F| − |U|))²`. -/
theorem weightedArgument_pair_prob_le {F : Type} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    [CharP F p] {T : ℕ} {needles : List F}
    {tbl : Fin T → F} (m : Fin T → F) (U : Finset F) [Nonempty {x : F // x ∉ U}]
    (hU : ∀ j, tbl j ∈ U) (hchar : needles.length < p) (hout : ∃ v ∈ needles, ∀ j, tbl j ≠ v) :
    Pr[a ← ({x : F // x ∉ U} × {x : F // x ∉ U}) :
        weightedArgument needles tbl m a.1 = true ∧ weightedArgument needles tbl m a.2 = true] ≤
      (((((needles.length + T - 1 : ℕ) : ℝ≥0) / (Fintype.card F - U.card : ℕ)) ^ 2 : ℝ≥0) :
        ℝ≥0∞) := by
  have h := weightedArgument_prob_le m U hU hchar hout
  rw [sq]
  exact probUniform_prod_and_le h h

/-- **Rounding the squared bound**: for naturals with `N² + 2U ≤ K`, `(N/(K − U))² ≤ 1/K`. -/
theorem sq_div_card_sub_le {N U K : ℕ} (h : N ^ 2 + 2 * U ≤ K) :
    ((N : ℝ≥0) / (K - U : ℕ)) ^ 2 ≤ 1 / K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have hN : N = 0 := by nlinarith
    simp [hN]
  have hUK : U < K := by omega
  obtain ⟨e, he⟩ : ∃ e, K - U = U + N ^ 2 + e := ⟨K - U - U - N ^ 2, by omega⟩
  have hKe : K = U + (U + N ^ 2 + e) := by omega
  have hnat : N ^ 2 * K ≤ (K - U) ^ 2 := by
    rw [he, hKe]
    nlinarith [Nat.zero_le (U * N ^ 2), Nat.zero_le (U * e), Nat.zero_le (N ^ 2 * e),
      Nat.zero_le (U ^ 2), Nat.zero_le (e ^ 2)]
  have hpos : (0 : ℝ≥0) < (K - U : ℕ) := by exact_mod_cast (show 0 < K - U by omega)
  rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) (by exact_mod_cast hK), one_mul]
  exact_mod_cast hnat

end Range

end GordieHowe
