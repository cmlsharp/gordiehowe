-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Algebra.SquareBijective
public import GordieHowe.Foundations.Probability.AffineHyperplaneCount
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The Frobenius response: its event and its count

The squaring relations `y_i = x_i ^ 2` (`i < n`) of a packing stage's squaring chains, checked
without product triples (`lib/gordiehowe/compiler/tree_zk.h`, `TreeRows::frobenius`): the prover
has committed two more cells `r` and `b` (honestly `b = r ^ 2`, under no constraint); the
verifier draws `δ ∈ K ^ n`; the prover sends `RESP = r + Σ_i δ_i x_i`; two affine rows join the
commitment's, `r + Σ_i δ_i x_i = RESP` and `b + Σ_i δ_i ^ 2 y_i = RESP ^ 2` (`FrobRows`).

In characteristic 2 squaring is additive, so the rows imply `Star` (`frobRows_star`), the
equation `(r ^ 2 + b) + Σ_i δ_i ^ 2 (x_i ^ 2 + y_i) = 0`, in which `RESP` does not occur. `Star`
is affine in the vector `(δ_i ^ 2)_i`, and squaring is a bijection of a finite field of
characteristic 2 (`pi_sq_bijective`), so when some relation fails `Star` holds at exactly
`|K| ^ (n - 1)` of the `δ` (`card_star_eq`): the bad event `FrobBad` has probability at most
`1/|K|` (`card_frobBad_le`), whatever `b`.

Characteristic 2 (`[CharP K 2]`) enters in `frobRows_star` (squaring additive),
`frobRows_honest` (the same, for the honest response) and the counts (squaring bijective, and
`x ^ 2 + y = 0` only at `y = x ^ 2`).
-/

namespace GordieHowe.Frobenius

open scoped NNReal

variable {K : Type} [Field K] {n : ℕ}

/-- **The squaring relations hold**: `y_i = x_i ^ 2` for every `i`. -/
def Chains (x y : Fin n → K) : Prop := ∀ i, y i = x i ^ 2

/-- **The relations of two lists hold exactly when each list's hold**: the relations of several
squaring-chain stages, concatenated into one response, are checked together. -/
theorem chains_append_iff {n₁ n₂ : ℕ} (x₁ y₁ : Fin n₁ → K) (x₂ y₂ : Fin n₂ → K) :
    Chains (Fin.append x₁ x₂) (Fin.append y₁ y₂) ↔ Chains x₁ y₁ ∧ Chains x₂ y₂ := by
  simp only [Chains, Fin.forall_fin_add, Fin.append_left, Fin.append_right]

/-- **The combined equation** after the challenge `δ`:
`(r ^ 2 + b) + Σ_i δ_i ^ 2 (x_i ^ 2 + y_i) = 0`. -/
def Star (r b : K) (x y δ : Fin n → K) : Prop :=
  (r ^ 2 + b) + ∑ i, δ i ^ 2 * (x i ^ 2 + y i) = 0

/-- **The challenge `δ` is bad**: some squaring relation fails, and the combined equation holds
at `δ`. -/
def FrobBad (r b : K) (x y δ : Fin n → K) : Prop := ¬ Chains x y ∧ Star r b x y δ

/-- **The two rows of the response hold** at the challenge `δ` and the response `resp`: the
linear row `r + Σ_i δ_i x_i = resp` and the squared row `b + Σ_i δ_i ^ 2 y_i = resp ^ 2`. -/
def FrobRows (r b : K) (x y δ : Fin n → K) (resp : K) : Prop :=
  r + ∑ i, δ i * x i = resp ∧ b + ∑ i, δ i ^ 2 * y i = resp ^ 2

/-- **The combined equation holds or the challenge is bad.** -/
theorem chains_or_frobBad_of_star {r b : K} {x y δ : Fin n → K} (h : Star r b x y δ) :
    Chains x y ∨ FrobBad r b x y δ :=
  (em _).imp_right fun hc => ⟨hc, h⟩

/-- **The rows imply the combined equation** in characteristic 2, for every response: square the
linear row (squaring is additive) and add the squared row; the response cancels. -/
theorem frobRows_star [CharP K 2] {r b resp : K} {x y δ : Fin n → K}
    (h : FrobRows r b x y δ resp) : Star r b x y δ := by
  obtain ⟨h1, h2⟩ := h
  have hsq : resp ^ 2 = r ^ 2 + ∑ i, δ i ^ 2 * x i ^ 2 := by
    rw [← h1, add_pow_char, sum_pow_char]
    simp only [mul_pow]
  have h2' := h2.trans hsq
  simp only [Star, mul_add, Finset.sum_add_distrib]
  linear_combination h2' + (r ^ 2 + ∑ i, δ i ^ 2 * x i ^ 2) * CharTwo.two_eq_zero (R := K)

/-- **The honest response satisfies the rows** in characteristic 2: with `b = r ^ 2` and
`y_i = x_i ^ 2`, at every challenge. -/
theorem frobRows_honest [CharP K 2] (r : K) (x δ : Fin n → K) :
    FrobRows r (r ^ 2) x (fun i => x i ^ 2) δ (r + ∑ i, δ i * x i) := by
  refine ⟨rfl, ?_⟩
  rw [add_pow_char, sum_pow_char]
  simp only [mul_pow]

variable [Fintype K] [DecidableEq K]

/-- **The combined equation of a failing relation holds at exactly `|K| ^ (n - 1)` challenges**
in characteristic 2, whatever `r` and `b`: `δ ↦ (δ_i ^ 2)_i` is a bijection of `K ^ n`, and
`Star` is an affine hyperplane in the squares. -/
theorem card_star_eq [CharP K 2] (r b : K) (x y : Fin n → K) (h : ¬ Chains x y)
    [DecidablePred (Star r b x y)] :
    (Finset.univ.filter (Star r b x y)).card = Fintype.card K ^ (n - 1) := by
  obtain ⟨i₀, hi₀⟩ := not_forall.mp h
  have he : x i₀ ^ 2 + y i₀ ≠ 0 := fun h0 => hi₀ <| by
    rw [eq_neg_of_add_eq_zero_right h0, CharTwo.neg_eq]
  have hb := pi_sq_bijective K (Fin n)
  rw [Finset.card_nbij (fun δ i => δ i ^ 2) (fun δ hδ => ?_) hb.1.injOn (fun t ht => ?_),
    card_affine_eq (r ^ 2 + b) (fun i => x i ^ 2 + y i) i₀ he, Fintype.card_fin]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hδ ⊢
    exact hδ
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
    obtain ⟨δ, rfl⟩ := hb.2 t
    exact ⟨δ, by simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Star] using ht, rfl⟩

/-- **At most `1/|K|` of the challenges are bad** in characteristic 2, whatever `r` and `b`
(`card_star_eq`). -/
theorem card_frobBad_le [CharP K 2] (r b : K) (x y : Fin n → K)
    [DecidablePred (FrobBad r b x y)] :
    ((Finset.univ.filter (FrobBad r b x y)).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) * Fintype.card (Fin n → K) := by
  classical
  by_cases hc : Chains x y
  · rw [Finset.filter_false_of_mem fun δ _ hδ => hδ.1 hc, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨i₀, -⟩ := not_forall.mp hc
    have hle : (Finset.univ.filter (FrobBad r b x y)).card ≤
        (Finset.univ.filter (Star r b x y)).card :=
      Finset.card_le_card fun δ hδ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        exact hδ.2
    have hq : (Fintype.card K : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₀.pos; omega⟩
    calc ((Finset.univ.filter (FrobBad r b x y)).card : ℝ≥0)
        ≤ (Finset.univ.filter (Star r b x y)).card := by exact_mod_cast hle
      _ = (Fintype.card K : ℝ≥0) ^ m := by
        rw [card_star_eq r b x y hc, Nat.add_sub_cancel]
        push_cast
        rfl
      _ = (1 / Fintype.card K : ℝ≥0) * Fintype.card (Fin (m + 1) → K) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        push_cast
        rw [pow_succ]
        field_simp

end GordieHowe.Frobenius
