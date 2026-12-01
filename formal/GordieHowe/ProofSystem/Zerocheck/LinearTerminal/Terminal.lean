-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.FieldSkipMono
public import GordieHowe.ProofSystem.Zerocheck.QuadRule
public import GordieHowe.Foundations.Probability.AffineConditionCount

@[expose] public section

/-!
# The linear terminal of a degree-two relation

The terminal of a batch under the linear terminal
(`lib/gordiehowe/compiler/field_skip.h`, `MaskedFieldSkip`, `linear = linear_terminal && D == 2`)
for a relation `Q` on `k` operands, stated for any function `Q` with a degree-two expansion along
the pads (`QuadAlong`), of which a `MonoRelation` of degree at most two is an instance
(`quadAlong_monoRelation`, with `cross` the C++ `cross` and `top` the C++ `top`).

With `c` the claim at the cells, `x` the operands' extension at the point, `p` the operand pads:

* before `r` the state is `c = Q x`; after `r` it is `TermAt` (the terminal row at the honest
  decoding `x + r p`); the bad event `LinBad` has at most `2/|Ch|` of the challenges
  (`card_linBad_le`), with no hypothesis on `p_top` nor on `e`;
* after the sent `m` the state is `TermMsg` (the terminal row with `m`, and `m_j − r p_j = x_j`),
  which implies `TermAt` for every `m` (`termMsg_termAt`);
* after `u` the state is `OpenOut` (both rows hold); it gives `TermMsg` or the bad event
  `OpenBad`, at most `1/|K|` of the `u` (`card_openBad_le`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open Polynomial Sumcheck
open scoped NNReal

variable {K : Type} [Field K] {k : ℕ}

/-! ### The expansion along the pads -/

/-- **`Q` has the degree-two expansion `E`, `T` along `p` at `x`**: `Q(x + r p) = Q x + r E +
r² T` for every `r`. -/
def QuadAlong (Q : (Fin k → K) → K) (x p : Fin k → K) (E T : K) : Prop :=
  ∀ r : K, Q (x + r • p) = Q x + r * E + r ^ 2 * T

variable {D : ℕ}

/-- **The cross term** of a relation at `x` along `p` (`field_skip.h`, `cross`): per monomial the
coefficient times the sum, over its factors, of that factor's pad times the other factors'
operands; the coefficient of `r` in `Q(x + r p)` when every monomial has degree at most two. -/
def cross (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) : K :=
  ∑ i, R.coeff i * ∑ t, p (R.ops i t) * ∏ t' ∈ Finset.univ.erase t, x (R.ops i t')

/-- **The top term** of a relation at the pads `p` (`field_skip.h`, `top`): the sum over the
monomials of degree two of the coefficient times the product of the pads. -/
def top (R : Sumcheck.FieldSkip.MonoRelation K k D) (p : Fin k → K) : K :=
  ∑ i, if R.deg i = 2 then R.coeff i * ∏ t, p (R.ops i t) else 0

/-- **A monomial of degree one or two along `p`**: `∏_t (x + r p)_{f t} = ∏_t x_{f t} +
r Σ_t p_{f t} ∏_{t' ≠ t} x_{f t'} + r² ∏_t p_{f t}` (the last term only at degree two). -/
theorem prod_add_smul_of_le_two {d : ℕ} (h0 : 0 < d) (h2 : d ≤ 2) (f : Fin d → Fin k)
    (x p : Fin k → K) (r : K) :
    ∏ t, (x + r • p) (f t) = ∏ t, x (f t) +
      r * ∑ t, p (f t) * ∏ t' ∈ Finset.univ.erase t, x (f t') +
      r ^ 2 * (if d = 2 then ∏ t, p (f t) else 0) := by
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · simp
  · have h0' : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have h1' : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, h0', h1', Finset.prod_singleton,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
    ring

/-- **A relation of degree at most two has the expansion `cross`, `top`** along every `p`, in
every characteristic. -/
theorem quadAlong_monoRelation (R : Sumcheck.FieldSkip.MonoRelation K k 2) (x p : Fin k → K) :
    QuadAlong R.eval x p (cross R x p) (top R p) := by
  intro r
  have hi : ∀ i, R.coeff i * ∏ t, (x + r • p) (R.ops i t) =
      R.coeff i * ∏ t, x (R.ops i t) +
        r * (R.coeff i * ∑ t, p (R.ops i t) * ∏ t' ∈ Finset.univ.erase t, x (R.ops i t')) +
        r ^ 2 * (if R.deg i = 2 then R.coeff i * ∏ t, p (R.ops i t) else 0) := fun i => by
    rw [prod_add_smul_of_le_two (R.deg_pos i) (R.deg_le i)]
    split_ifs <;> ring
  simp only [Sumcheck.FieldSkip.MonoRelation.eval, cross, top]
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### The terminal challenge `r` -/

/-- **The state after `r`**: the terminal row at the honest decoding
`x + r p`, `c = Q(x + r p) − r (d + p_D) − r² p_top`. -/
def TermAt (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD pTop r : K) : Prop :=
  c = Q (x + r • p) - r * (d + pD) - r ^ 2 * pTop

/-- **The terminal challenge is bad**: the claim is false and the state after `r` holds. -/
def LinBad (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD pTop r : K) : Prop :=
  c ≠ Q x ∧ TermAt Q c x p d pD pTop r

/-- **At most two terminal challenges are bad**, among the challenges of any finite type `Ch`
embedded in the field: `card_roots_le` on `C (T − p_top) X² + C (E − d − p_D) X + C (Q x − c)`,
nonzero by `quadratic_ne_zero` from `c ≠ Q x`. No hypothesis on `p_top`, none on `e`. -/
theorem card_linBad_le {Ch : Type} [Fintype Ch] (e : Ch ↪ K) {Q : (Fin k → K) → K}
    {x p : Fin k → K} {E T : K} (h : QuadAlong Q x p E T) (c d pD pTop : K)
    [DecidablePred fun r : Ch => LinBad Q c x p d pD pTop (e r)] :
    ((Finset.univ.filter fun r : Ch => LinBad Q c x p d pD pTop (e r)).card : ℝ≥0) ≤
      (2 / Fintype.card Ch : ℝ≥0) * Fintype.card Ch := by
  by_cases hc : c = Q x
  · have hA : (Finset.univ.filter fun r : Ch => LinBad Q c x p d pD pTop (e r)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ hb => hb.1 hc
    rw [hA, Finset.card_empty, Nat.cast_zero]
    positivity
  · refine card_roots_le e (C (T - pTop) * X ^ 2 + C (E - d - pD) * X + C (Q x - c))
      (quadratic_ne_zero _ _ _ (sub_ne_zero.mpr (Ne.symm hc))) ?_ _ fun r hb => ?_
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ?_ ?_)) ?_)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; norm_num)
      · rw [natDegree_C]; norm_num
    · have h2 := hb.2
      rw [TermAt, h (e r)] at h2
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination -h2

/-- **The state after `r` gives the claim or a bad challenge.** -/
theorem termAt_cases {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K} {d pD pTop r : K}
    (h : TermAt Q c x p d pD pTop r) : c = Q x ∨ LinBad Q c x p d pD pTop r := by
  by_cases hc : c = Q x
  · exact Or.inl hc
  · exact Or.inr ⟨hc, h⟩

/-! ### The terminal message `m` -/

/-- **The state after `m`**: the terminal row with `m`, and the decoded
values are the operands, `m_j − r p_j = x_j`. -/
def TermMsg (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD pTop r : K)
    (m : Fin k → K) : Prop :=
  c = Q m - r * (d + pD) - r ^ 2 * pTop ∧ ∀ j, m j - r * p j = x j

/-- **The state after `m` implies the state after `r`, for every `m`.** -/
theorem termMsg_termAt {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K} {d pD pTop r : K}
    {m : Fin k → K} (h : TermMsg Q c x p d pD pTop r m) : TermAt Q c x p d pD pTop r := by
  have hm : m = x + r • p := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h.2 j
  rw [TermAt, ← hm]
  exact h.1

/-! ### The opening challenge `u` -/

/-- **The state after `u`**: the terminal row and the opening row,
`Σ_j u_j (m_j − r p_j) = Σ_j u_j x_j`. -/
def OpenOut (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD pTop r : K)
    (m u : Fin k → K) : Prop :=
  c = Q m - r * (d + pD) - r ^ 2 * pTop ∧ ∑ j, u j * (m j - r * p j) = ∑ j, u j * x j

/-- **The opening challenge is bad** for the error `v = m − r p − x`: `v ≠ 0` and `u` annihilates
it. -/
def OpenBad (v u : Fin k → K) : Prop := (∃ j, v j ≠ 0) ∧ ∑ j, u j * v j = 0

/-- **At most `1/|K|` of the opening challenges are bad** (`card_affine_le` at constant `0`). -/
theorem card_openBad_le [Fintype K] [DecidableEq K] (v : Fin k → K)
    [DecidablePred (OpenBad v)] :
    ((Finset.univ.filter (OpenBad v)).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) * Fintype.card (Fin k → K) := by
  by_cases hv : ∃ j, v j ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hv
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_))
      (card_affine_le 0 v j₀ hj₀)
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, by rw [zero_add]; exact hu.2.2⟩
  · have hA : Finset.univ.filter (OpenBad v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun u _ hb => hv hb.1
    rw [hA, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **The state after `u` gives the state after `m` or a bad `u`.** -/
theorem openOut_cases {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K} {d pD pTop r : K}
    {m u : Fin k → K} (h : OpenOut Q c x p d pD pTop r m u) :
    TermMsg Q c x p d pD pTop r m ∨ OpenBad (fun j => m j - r * p j - x j) u := by
  by_cases hv : ∃ j, m j - r * p j - x j ≠ 0
  · refine Or.inr ⟨hv, ?_⟩
    show ∑ j, u j * (m j - r * p j - x j) = 0
    rw [show (∑ j, u j * (m j - r * p j - x j)) =
        (∑ j, u j * (m j - r * p j)) - ∑ j, u j * x j by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring, h.2, sub_self]
  · push Not at hv
    exact Or.inl ⟨h.1, fun j => sub_eq_zero.mp (hv j)⟩

end GordieHowe.BatchedZerocheck.Linear
