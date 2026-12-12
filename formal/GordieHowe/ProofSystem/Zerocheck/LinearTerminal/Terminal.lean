-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.FieldSkipMono
public import GordieHowe.ProofSystem.Zerocheck.QuadRule
public import GordieHowe.Foundations.Probability.AffineConditionCount

@[expose] public section

/-!
# The linear terminal

The terminal of a batch under the linear terminal
(`lib/gordiehowe/compiler/field_skip.h`, `MaskedFieldSkip` with `linear`, a relation of degree at
most `D`). With `x` the terminal operands and `p` their pads,
`Q(x + r p) = Q(x) + Σ_{k=1}^{D−1} r^k E_k(x, p) + r^D Q_D(p)` (`eval_add_smul_eq`): the relation
along the line (`alongPoly`), its cross terms `E_k` (`cross`, the C++ `middle`) and its top part
`Q_D` (`top`, the C++ `top`). The prover sends the `D − 1` values `d_k = E_k − p_{D,k}`, receives
`r`, and sends `m = x + r p`; the check is `c = Q(m) − Σ_k r^k (d_k + p_{D,k}) − r^D p_top`. The
states are stated for any function `Q` with an expansion of degree at most `D` along the pads
(`PolyAlong`), of which a `MonoRelation` of degree at most `D` is an instance
(`polyAlong_monoRelation`).

With `c` the claim at the cells, `x` the operands' extension at the point, `p` the operand pads:

* before `r` the state is `c = Q x`; after `r` it is `TermAt` (the terminal row at the honest
  decoding `x + r p`); the bad event `LinBad` has at most `D/|Ch|` of the challenges
  (`card_linBad_le`; a false claim passes for at most `D` values of `r`), with no hypothesis on
  `p_top` nor on `e`;
* after the sent `m` the state is `TermMsg` (the terminal row with `m`, and `m_j − r p_j = x_j`),
  which implies `TermAt` for every `m` (`termMsg_termAt`);
* after `u` the state is `OpenOut` (both rows hold); it gives `TermMsg` or the bad event
  `OpenBad`, at most `1/|K|` of the `u` (`card_openBad_le`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open Polynomial Sumcheck
open scoped NNReal

variable {K : Type} [Field K] {k : ℕ}

variable {D : ℕ}

/-! ### The expansion along the pads -/

/-- **`Q` has the degree-`D` expansion `A` along `p` at `x`**: `Q(x + r p) = A(r)` for every `r`,
with `A` of degree at most `D`. -/
def PolyAlong (D : ℕ) (Q : (Fin k → K) → K) (x p : Fin k → K) (A : K[X]) : Prop :=
  A.natDegree ≤ D ∧ ∀ r : K, Q (x + r • p) = A.eval r

/-- The constant coefficient of an expansion along `p` at `x` is `Q x`. -/
theorem PolyAlong.coeff_zero {D : ℕ} {Q : (Fin k → K) → K} {x p : Fin k → K} {A : K[X]}
    (h : PolyAlong D Q x p A) : A.coeff 0 = Q x := by
  rw [coeff_zero_eq_eval_zero, ← h.2 0, zero_smul, add_zero]

/-- A product of `d` lines `a t + X b t` has degree at most `d`. -/
theorem natDegree_prod_lines_le (d : ℕ) (a b : Fin d → K) :
    (∏ t, (C (a t) + C (b t) * X)).natDegree ≤ d := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans ?_)
  · rw [add_comm]
    exact natDegree_linear_le
  · simp

/-- The coefficient of `X^d` in a product of `d` lines `a t + X b t` is the product of the
slopes. -/
theorem coeff_prod_lines_self (d : ℕ) (a b : Fin d → K) :
    (∏ t, (C (a t) + C (b t) * X)).coeff d = ∏ t, b t := by
  have h := coeff_prod_of_natDegree_le (s := Finset.univ) (fun t => C (a t) + C (b t) * X) 1
    fun t _ => by
      rw [add_comm]
      exact natDegree_linear_le
  rw [Finset.card_univ, Fintype.card_fin, mul_one] at h
  rw [h]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp

/-- **The relation along the line `x + X p`**: per monomial its coefficient times the product of
its factors' lines `x_a + X p_a`. Its value at `r` is `Q(x + r p)` (`eval_alongPoly`), and its
coefficients are the C++ `MaskedFieldSkip::middle` and `top` (`coeff_alongPoly_succ`,
`coeff_alongPoly_degree`). -/
noncomputable def alongPoly (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) :
    K[X] :=
  ∑ i, C (R.coeff i) * ∏ t, (C (x (R.ops i t)) + C (p (R.ops i t)) * X)

/-- The relation along the line at `r` is the relation at `x + r p`. -/
theorem eval_alongPoly (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) (r : K) :
    (alongPoly R x p).eval r = R.eval (x + r • p) := by
  simp only [alongPoly, Sumcheck.FieldSkip.MonoRelation.eval, eval_finsetSum, eval_mul, eval_C,
    eval_prod, eval_add, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
  ring

/-- The relation along the line has degree at most `D`. -/
theorem natDegree_alongPoly_le (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) :
    (alongPoly R x p).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_lines_le _ _ _).trans (R.deg_le i))

/-- **A relation of degree at most `D` has the expansion `alongPoly`** along every `p`, in every
characteristic. -/
theorem polyAlong_monoRelation (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) :
    PolyAlong D R.eval x p (alongPoly R x p) :=
  ⟨natDegree_alongPoly_le R x p, fun r => (eval_alongPoly R x p r).symm⟩

/-- **The coefficient of `r^j` along the line** `x + r p` of a relation: per monomial its
coefficient times that of its product of lines, expanded one factor at a time (`lineProdCoeff`,
the C++ `round_sums` recurrence). -/
def lineCoeff (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) (j : ℕ) : K :=
  ∑ i, R.coeff i * Sumcheck.FieldSkip.lineProdCoeff (R.deg i) (fun t => x (R.ops i t))
    (fun t => p (R.ops i t)) j

/-- The coefficients of the relation along the line are `lineCoeff`. -/
theorem coeff_alongPoly (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) (j : ℕ) :
    (alongPoly R x p).coeff j = lineCoeff R x p j := by
  simp only [alongPoly, lineCoeff, finsetSum_coeff, coeff_C_mul,
    Sumcheck.FieldSkip.lineProdCoeff_eq]

/-- **The cross terms** (`field_skip.h`, `MaskedFieldSkip::middle`): `E_1, …, E_{D−1}`, those of
`r^1, …, r^{D−1}` in `Q(x + r p)` (`lineCoeff`). -/
def cross (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) : Fin (D - 1) → K :=
  fun j => lineCoeff R x p (j.val + 1)

/-- The cross terms are the middle coefficients of the relation along the line. -/
theorem coeff_alongPoly_succ (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K)
    (j : Fin (D - 1)) : (alongPoly R x p).coeff (j.val + 1) = cross R x p j :=
  coeff_alongPoly R x p _

/-- **The top part** of a relation of degree at most `D` at the pads `p` (`field_skip.h`,
`MaskedFieldSkip::top`): the sum over the monomials of degree `D` of the coefficient times the
product of the pads. -/
def top (R : Sumcheck.FieldSkip.MonoRelation K k D) (p : Fin k → K) : K :=
  ∑ i, if R.deg i = D then R.coeff i * ∏ t, p (R.ops i t) else 0

/-- The coefficient of `X^D` of the relation along the line is the top part. -/
theorem coeff_alongPoly_degree (R : Sumcheck.FieldSkip.MonoRelation K k D) (x p : Fin k → K) :
    (alongPoly R x p).coeff D = top R p := by
  simp only [alongPoly, finsetSum_coeff, coeff_C_mul, top]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [congrArg (Polynomial.coeff _) h.symm, coeff_prod_lines_self]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_prod_lines_le _ _ _).trans_lt
      (lt_of_le_of_ne (R.deg_le i) h)), mul_zero]

/-- **The expansion along the pads** (`field_skip.h`):
`Q(x + r p) = Q(x) + Σ_{k=1}^{D−1} r^k E_k(x, p) + r^D Q_D(p)`, in every characteristic. -/
theorem eval_add_smul_eq (R : Sumcheck.FieldSkip.MonoRelation K k D) (hD : D ≠ 0)
    (x p : Fin k → K) (r : K) :
    R.eval (x + r • p) =
      R.eval x + ∑ j : Fin (D - 1), r ^ (j.val + 1) * cross R x p j + r ^ D * top R p := by
  obtain ⟨D', rfl⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero hD)
  rw [← eval_alongPoly, eval_eq_sum_range' (n := 0 + D' + 1 + 1)
    ((natDegree_alongPoly_le R x p).trans_lt (Nat.lt_succ_self _)), Finset.sum_range_succ,
    Finset.sum_range_succ', coeff_alongPoly_degree, (polyAlong_monoRelation R x p).coeff_zero]
  have hm : ∀ j : Fin (0 + D' + 1 - 1), (alongPoly R x p).coeff (j.val + 1) * r ^ (j.val + 1) =
      r ^ (j.val + 1) * cross R x p j := fun j => by
    rw [coeff_alongPoly_succ, mul_comm]
  rw [← Finset.sum_congr rfl fun j _ => hm j]
  rw [Fin.sum_univ_eq_sum_range (fun i => (alongPoly R x p).coeff (i + 1) * r ^ (i + 1))]
  simp only [pow_zero, mul_one, zero_add, Nat.add_sub_cancel]
  ring

/-! ### The opening challenge -/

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

/-! ### The terminal challenge `r` -/

/-- **The masked middle terms** of the terminal row at degree `D`:
`Σ_{k=1}^{D−1} r^k (d_k + p_{D,k})`. -/
def midTerms (D : ℕ) (r : K) (d pD : Fin (D - 1) → K) : K :=
  ∑ j, r ^ (j.val + 1) * (d j + pD j)

/-- **The state after `r`**: the terminal row at the honest decoding `x + r p`,
`c = Q(x + r p) − Σ_k r^k (d_k + p_{D,k}) − r^D p_top`. -/
def TermAt (D : ℕ) (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD : Fin (D - 1) → K)
    (pTop r : K) : Prop :=
  c = Q (x + r • p) - midTerms D r d pD - r ^ D * pTop

/-- **The terminal challenge is bad**: the claim is false and the state after `r`
holds. -/
def LinBad (D : ℕ) (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD : Fin (D - 1) → K)
    (pTop r : K) : Prop :=
  c ≠ Q x ∧ TermAt D Q c x p d pD pTop r

/-- **At most `D` terminal challenges are bad**, among the challenges of any finite type `Ch`
embedded in the field: `card_roots_le_of_natDegree_le` on the check's difference
`A − Σ_k (d_k + p_{D,k}) X^k − p_top X^D − c`, of degree at most `D` and with constant term
`Q x − c ≠ 0`; a false claim passes for at most `D` values of `r` (`field_skip.h`). No hypothesis
on `p_top` nor on `e`. -/
theorem card_linBad_le {Ch : Type} [Fintype Ch] (e : Ch ↪ K) (hD : D ≠ 0)
    {Q : (Fin k → K) → K} {x p : Fin k → K} {A : K[X]} (h : PolyAlong D Q x p A) (c : K)
    (d pD : Fin (D - 1) → K) (pTop : K)
    [DecidablePred fun r : Ch => LinBad D Q c x p d pD pTop (e r)] :
    ((Finset.univ.filter fun r : Ch => LinBad D Q c x p d pD pTop (e r)).card : ℝ≥0) ≤
      ((D : ℝ≥0) / Fintype.card Ch) * Fintype.card Ch := by
  by_cases hc : c = Q x
  · have hA : (Finset.univ.filter fun r : Ch => LinBad D Q c x p d pD pTop (e r)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ hb => hb.1 hc
    rw [hA, Finset.card_empty, Nat.cast_zero]
    positivity
  · refine card_roots_le_of_natDegree_le e
      (A - ∑ j : Fin (D - 1), C (d j + pD j) * X ^ (j.val + 1) - C pTop * X ^ D - C c)
      (fun h0 => hc ?_) ?_ _ fun r hb => ?_
    · have h1 := congrArg (fun q : K[X] => q.coeff 0) h0
      simp [coeff_C, hD.symm, h.coeff_zero] at h1
      exact (sub_eq_zero.mp h1).symm
    · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le h.1 ?_)) ?_)) ?_)
      · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := j.isLt
        omega
      · exact natDegree_C_mul_X_pow_le _ _
      · rw [natDegree_C]
        exact Nat.zero_le _
    · have h2 := hb.2
      rw [TermAt, h.2 (e r), midTerms] at h2
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [Finset.sum_congr rfl fun j _ => mul_comm (d j + pD j) (e r ^ (j.val + 1))]
      linear_combination -h2

/-- **The state after `r` gives the claim or a bad challenge.** -/
theorem termAt_cases {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K} {d pD : Fin (D - 1) → K}
    {pTop r : K} (h : TermAt D Q c x p d pD pTop r) : c = Q x ∨ LinBad D Q c x p d pD pTop r :=
  (em (c = Q x)).imp_right fun hc => ⟨hc, h⟩

/-- **The state after `m`**: the terminal row with `m`, and the decoded values are the
operands, `m_j − r p_j = x_j`. -/
def TermMsg (D : ℕ) (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD : Fin (D - 1) → K)
    (pTop r : K) (m : Fin k → K) : Prop :=
  c = Q m - midTerms D r d pD - r ^ D * pTop ∧ ∀ j, m j - r * p j = x j

/-- **The state after `m` implies the state after `r`, for every `m`.** -/
theorem termMsg_termAt {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K}
    {d pD : Fin (D - 1) → K} {pTop r : K} {m : Fin k → K}
    (h : TermMsg D Q c x p d pD pTop r m) : TermAt D Q c x p d pD pTop r := by
  have hm : m = x + r • p := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h.2 j
  rw [TermAt, ← hm]
  exact h.1

/-- **The state after `u`**: the terminal row and the opening row,
`Σ_j u_j (m_j − r p_j) = Σ_j u_j x_j`. -/
def OpenOut (D : ℕ) (Q : (Fin k → K) → K) (c : K) (x p : Fin k → K) (d pD : Fin (D - 1) → K)
    (pTop r : K) (m u : Fin k → K) : Prop :=
  c = Q m - midTerms D r d pD - r ^ D * pTop ∧ ∑ j, u j * (m j - r * p j) = ∑ j, u j * x j

/-- **The state after `u` gives the state after `m` or a bad `u`.** -/
theorem openOut_cases {Q : (Fin k → K) → K} {c : K} {x p : Fin k → K}
    {d pD : Fin (D - 1) → K} {pTop r : K} {m u : Fin k → K}
    (h : OpenOut D Q c x p d pD pTop r m u) :
    TermMsg D Q c x p d pD pTop r m ∨ OpenBad (fun j => m j - r * p j - x j) u := by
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
