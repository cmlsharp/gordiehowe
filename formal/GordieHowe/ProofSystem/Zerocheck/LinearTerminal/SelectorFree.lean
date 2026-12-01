-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.Coefficient
public import GordieHowe.ProofSystem.Zerocheck.EqFactored
public import GordieHowe.ProofSystem.Zerocheck.QuadRule

@[expose] public section

/-!
# The selector-free rounds of a degree-two zerocheck

The rounds of a batch under the selector-free claim update
(`field_skip.h`, `selector_free`), at degree two. Round `i` sends the coefficients
`(q₁, q₂)` of the implied polynomial `gImp c ρ_i q = (c − ρ_i (q₁ + q₂)) + q₁ X + q₂ X²`, and the
verifier's claim becomes `c + (s_i − ρ_i) q₁ + (s_i² − ρ_i) q₂ = gImp(s_i)` (`sfStep`): no factor
`eq(ρ_i, s_i)`, so the update differs from `EqFactoredDeg.step` in more than the charge.

* `sfRule ρ`: the round as a `Rule` (`resp := gImp`, `read p := (1 − ρ) p(0) + ρ p(1)`),
  so the round's bad event is `Rule.Bad` and its count `Rule.card_bad_le`, `2/|K|`.
* `eqSuffix ρ i`: the weight `eq(ρ_{≥i}, ·)` as a polynomial in the variables from `i` on;
  `sfTrueClaim f ρ s i = Σ_b eq(ρ_{≥i}, b) f(s_{<i}, b)` (`H_i`) and `sfTrueRound f ρ s i`, the true
  round polynomial `g_i` (the summand weighted by `eq(ρ_{>i}, ·)`, no factor in variable `i`).
  `H_i = (1 − ρ_i) g_i(0) + ρ_i g_i(1)` and `H_{i+1} = g_i(s_i)`.

Reused: `Sumcheck.Coefficient.trueClaim`, `Sumcheck.Coefficient.trueRound` (on the weighted
summand), `Sumcheck.Rule` and `Rule.card_bad_le` (`Zerocheck/QuadRule.lean`), and `LayerSumcheck`'s
marginals with `marginal_mul_of_invariant` for the factor `eq(ρ_i, ·)`.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open Polynomial Sumcheck GKR.LayerSumcheck

variable {K : Type} [Field K]

/-- **The implied round polynomial** of the incoming claim `c` and the coefficients `q`:
`(c − ρ (q₁ + q₂)) + q₁ X + q₂ X²`. -/
noncomputable def gImp (ρ c : K) (q : K × K) : K[X] :=
  C (c - ρ * (q.1 + q.2)) + C q.1 * X + C q.2 * X ^ 2

/-- **The selector-free claim update** (`rows_of`, selector-free:
`claim += Σ_d (s^d − ρ_i) q_{i,d}`). -/
def sfStep (ρ s c : K) (q : K × K) : K := c + (s - ρ) * q.1 + (s ^ 2 - ρ) * q.2

/-- The update is the implied polynomial at the challenge. -/
theorem eval_gImp (ρ c : K) (q : K × K) (s : K) : (gImp ρ c q).eval s = sfStep ρ s c q := by
  simp only [gImp, sfStep, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- **The implied polynomial reads its claim back** at the ends, weighted by `ρ`, for every
message. -/
theorem gImp_ends (ρ c : K) (q : K × K) :
    (1 - ρ) * (gImp ρ c q).eval 0 + ρ * (gImp ρ c q).eval 1 = c := by
  simp only [gImp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- The implied polynomial has degree at most two. -/
theorem natDegree_gImp_le (ρ c : K) (q : K × K) : (gImp ρ c q).natDegree ≤ 2 := by
  unfold gImp
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · rw [natDegree_C]
    norm_num
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; norm_num)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])

/-- **The selector-free round as a degree-two rule** at the point coordinate `ρ`. -/
noncomputable def sfRule (ρ : K) : Rule K (K × K) where
  resp c q := gImp ρ c q
  read := (1 - ρ) • (Polynomial.leval (0 : K)).toAddMonoidHom +
    ρ • (Polynomial.leval (1 : K)).toAddMonoidHom
  natDegree_resp c q := natDegree_gImp_le ρ c q
  read_resp c q := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe,
      Polynomial.leval_apply, smul_eq_mul]
    exact gImp_ends ρ c q

/-- The rule's reading: `(1 − ρ) p(0) + ρ p(1)`. -/
theorem sfRule_read (ρ : K) (p : K[X]) : (sfRule ρ).read p = (1 - ρ) * p.eval 0 + ρ * p.eval 1 := by
  simp only [sfRule, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    LinearMap.toAddMonoidHom_coe, Polynomial.leval_apply, smul_eq_mul]

/-- **The claims of the selector-free rounds**: `c₀`, then `sfStep` after each round. -/
def sfClaims {n : ℕ} (init : K) (ρ : Fin n → K) (q : Fin n → K × K) (s : Fin n → K) :
    Fin (n + 1) → K :=
  fun j => Fin.induction (motive := fun _ => K) init (fun i c => sfStep (ρ i) (s i) c (q i)) j

/-! ### The true weighted rounds -/

variable {n : ℕ}

/-- **A marginal of a product with a factor that the summed variables do not move** is the
marginal of the other factor times the factor's value. -/
theorem marginal_mul_of_invariant (q r : MvPolynomial (Fin n) K) (vs : List (Fin n))
    (hr : ∀ v ∈ vs, ∀ (e : Fin n → K) (a : K),
      MvPolynomial.eval₂ (RingHom.id K) (Function.update e v a) r =
        MvPolynomial.eval₂ (RingHom.id K) e r)
    (env : Fin n → K) :
    marginal (q * r) env vs = marginal q env vs * MvPolynomial.eval₂ (RingHom.id K) env r := by
  induction vs generalizing env with
  | nil => exact MvPolynomial.eval₂_mul _ _
  | cons v vs ih =>
    have hr' : ∀ w ∈ vs, ∀ (e : Fin n → K) (a : K),
        MvPolynomial.eval₂ (RingHom.id K) (Function.update e w a) r =
          MvPolynomial.eval₂ (RingHom.id K) e r := fun w hw => hr w (List.mem_cons_of_mem _ hw)
    show marginal (q * r) (Function.update env v 0) vs +
        marginal (q * r) (Function.update env v 1) vs =
      (marginal q (Function.update env v 0) vs + marginal q (Function.update env v 1) vs) *
        MvPolynomial.eval₂ (RingHom.id K) env r
    rw [ih hr', ih hr', hr v List.mem_cons_self, hr v List.mem_cons_self]
    ring

/-- **The factor `eq(ρ, X_v)`** in variable `v`: `ρ X_v + (1 − ρ)(1 − X_v)`. -/
noncomputable def eqVar (ρ : K) (v : Fin n) : MvPolynomial (Fin n) K :=
  MvPolynomial.C ρ * MvPolynomial.X v + MvPolynomial.C (1 - ρ) * (1 - MvPolynomial.X v)

/-- The factor `eq(ρ, X_v)` at an assignment `e`: `ρ e_v + (1 − ρ)(1 − e_v)`. -/
theorem eval₂_eqVar (ρ : K) (v : Fin n) (e : Fin n → K) :
    MvPolynomial.eval₂ (RingHom.id K) e (eqVar ρ v) = ρ * e v + (1 - ρ) * (1 - e v) := by
  simp [eqVar]

/-- **The weight `eq(ρ_{≥i}, ·)`** on the variables from `i` on. -/
noncomputable def eqSuffix (ρ : Fin n → K) (i : ℕ) : MvPolynomial (Fin n) K :=
  ∏ v ∈ Finset.univ.filter (fun v : Fin n => i ≤ v.val), eqVar (ρ v) v

/-- The weight from `i` is the factor of `i` times the weight from `i + 1`. -/
theorem eqSuffix_eq (ρ : Fin n → K) (i : Fin n) :
    eqSuffix ρ i.val = eqSuffix ρ (i.val + 1) * eqVar (ρ i) i := by
  have h : Finset.univ.filter (fun v : Fin n => i.val ≤ v.val) =
      insert i (Finset.univ.filter fun v : Fin n => i.val + 1 ≤ v.val) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hv
      rcases Nat.eq_or_lt_of_le hv with h | h
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr h
    · rintro (rfl | hv)
      · exact le_rfl
      · omega
  rw [eqSuffix, eqSuffix, h, Finset.prod_insert (by simp), mul_comm]

/-- The weight past the last variable is `1`. -/
theorem eqSuffix_of_le (ρ : Fin n → K) {i : ℕ} (hi : n ≤ i) : eqSuffix ρ i = 1 := by
  rw [eqSuffix, Finset.filter_false_of_mem fun v _ => by omega, Finset.prod_empty]

/-- The factor of `i` is not moved by the variables after `i`. -/
theorem eval₂_eqVar_update (ρ : K) {i v : Fin n} (hv : v ≠ i) (e : Fin n → K) (a : K) :
    MvPolynomial.eval₂ (RingHom.id K) (Function.update e v a) (eqVar ρ i) =
      MvPolynomial.eval₂ (RingHom.id K) e (eqVar ρ i) := by
  rw [eval₂_eqVar, eval₂_eqVar, Function.update_of_ne hv.symm]

/-- **The true claim before round `i`** (`H_i`): the summand weighted by `eq(ρ_{≥i}, ·)`, summed
over the variables from `i` on at the challenges before `i`. -/
noncomputable def sfTrueClaim (f : MvPolynomial (Fin n) K) (ρ s : Fin n → K) (i : Fin (n + 1)) :
    K :=
  Sumcheck.Coefficient.trueClaim (f * eqSuffix ρ i.val) s i

/-- **The true round polynomial of round `i`** (`g_i`): the summand weighted by `eq(ρ_{>i}, ·)`,
summed over the variables after `i`, as a polynomial in variable `i`. -/
noncomputable def sfTrueRound (f : MvPolynomial (Fin n) K) (ρ s : Fin n → K) (i : Fin n) : K[X] :=
  Sumcheck.Coefficient.trueRound (f * eqSuffix ρ (i.val + 1)) s i

/-- The weight past `i` has degree `0` in variable `i`. -/
theorem degreeOf_eqSuffix_succ (ρ : Fin n → K) (i : Fin n) :
    (eqSuffix ρ (i.val + 1)).degreeOf i = 0 := by
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  refine (Finset.sum_eq_zero fun v hv => ?_).le
  have hvi : v ≠ i := by
    intro h
    subst h
    simp at hv
  refine Nat.eq_zero_of_le_zero ?_
  unfold eqVar
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    simp [MvPolynomial.degreeOf_X, Ne.symm hvi]
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]
    · simp [MvPolynomial.degreeOf_X, Ne.symm hvi]

/-- The true round polynomial has degree at most two for a summand of degree at most two in
each variable. -/
theorem sfTrueRound_natDegree_le (f : MvPolynomial (Fin n) K) (hf : ∀ v, f.degreeOf v ≤ 2)
    (ρ s : Fin n → K) (i : Fin n) : (sfTrueRound f ρ s i).natDegree ≤ 2 := by
  refine (round_degree _ _ _ _).trans ((MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
  rw [degreeOf_eqSuffix_succ, add_zero]
  exact hf i

/-- **The true claim is read back from the true round.** -/
theorem sfRule_read_trueRound (f : MvPolynomial (Fin n) K) (ρ s : Fin n → K) (i : Fin n) :
    (sfRule (ρ i)).read (sfTrueRound f ρ s i) = sfTrueClaim f ρ s i.castSucc := by
  have hinv : ∀ v ∈ Sumcheck.Coefficient.suffix n (i.val + 1), ∀ (e : Fin n → K) (a : K),
      MvPolynomial.eval₂ (RingHom.id K) (Function.update e v a) (eqVar (ρ i) i) =
        MvPolynomial.eval₂ (RingHom.id K) e (eqVar (ρ i) i) := fun v hv e a =>
    eval₂_eqVar_update _ (fun h => by
      have := Sumcheck.Coefficient.le_of_mem_suffix hv
      rw [h] at this
      omega) e a
  rw [sfRule_read, sfTrueRound, Sumcheck.Coefficient.trueRound, round_eval, round_eval, sfTrueClaim,
    Sumcheck.Coefficient.trueClaim, Fin.val_castSucc, eqSuffix_eq, ← mul_assoc,
    Sumcheck.Coefficient.suffix_cons i]
  show _ = marginal _ (Function.update _ i 0) _ + marginal _ (Function.update _ i 1) _
  rw [marginal_mul_of_invariant _ _ _ hinv, marginal_mul_of_invariant _ _ _ hinv, eval₂_eqVar,
    eval₂_eqVar, Function.update_self, Function.update_self]
  ring

/-- **The true round at the challenge is the next true claim** (point 5). -/
theorem sfTrueRound_eval (f : MvPolynomial (Fin n) K) (ρ s : Fin n → K) (i : Fin n) :
    (sfTrueRound f ρ s i).eval (s i) = sfTrueClaim f ρ s i.succ := by
  rw [sfTrueRound, Sumcheck.Coefficient.trueRound_eval, sfTrueClaim, Fin.val_succ]

/-- The last true claim is the summand at the challenges. -/
theorem sfTrueClaim_last (f : MvPolynomial (Fin n) K) (ρ s : Fin n → K) :
    sfTrueClaim f ρ s (Fin.last n) = MvPolynomial.eval s f := by
  rw [sfTrueClaim, Fin.val_last, eqSuffix_of_le ρ le_rfl, mul_one,
    Sumcheck.Coefficient.trueClaim_last]

end GordieHowe.BatchedZerocheck.Linear
