-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Spec
public import GordieHowe.ProofSystem.GKR.SingleHand.QuadRound
public import GordieHowe.Model.IOP.RBR
public import GordieHowe.Foundations.Probability.AffineConditionCount

@[expose] public section

/-!
# The bad events of the single-hand GKR and their counts

For a fixed witness (the circuit's values and the committed pads), each challenge of the
single-hand protocol has an event that carries a false claim to a true one:

* a weights point (`WeightsBad`, `PointBad`): the claim errors are not all zero, and the
  combination by the fresh weights (and `alpha`) vanishes; at most `1/|F|` at the first point,
  `2/|F|` at a later one;
* a round (`Rule.Bad` of `shRule`): at most `2/|F|` (`Rule.card_bad_le`);
* a terminal (`TerminalBad`): the claim is not `A* B*` for the true `A*`, `B*`, and the terminal
  row at `(A*, B*)` vanishes at `r`; at most `2/|Ch|` for `r` in `Ch` embedded in the field;
* the last `alpha` (`AlphaBad`): at most `1/|F|`.
-/

namespace GordieHowe.GKR.SingleHand

open GordieHowe.Sumcheck

open scoped NNReal

variable {F : Type} [Field F]

/-- **The first weights point is bad** for the output errors `v` and the assertion errors `ε`: not
all are zero, and the weighted sum vanishes. -/
def WeightsBad {Out : Type} [Fintype Out] {n : ℕ} (v : Out → F) (ε : Fin n → F)
    (w : FirstWeights F Out n) : Prop :=
  ((∃ o, v o ≠ 0) ∨ ∃ k, ε k ≠ 0) ∧ ∑ o, w.out o * v o + ∑ k, w.rho k * ε k = 0

/-- **A later weights point is bad** for the errors `eA`, `eB` of the two claims handed down and
the assertion errors `ε`: not all are zero, and `eA + alpha eB + Σ ρ_k ε_k` vanishes. -/
def PointBad {n : ℕ} (eA eB : F) (ε : Fin n → F) (w : PointWeights F n) : Prop :=
  (eA ≠ 0 ∨ eB ≠ 0 ∨ ∃ k, ε k ≠ 0) ∧ eA + w.alpha * eB + ∑ k, w.rho k * ε k = 0

/-- **The terminal is bad** at `r`: the claim `C` is not `A* B*`, and the terminal row with the
pads `p_A`, `p_B`, `p_AB`, `p_D` and the cross message `d` vanishes at `(A*, B*)`. -/
def TerminalBad (C As Bs d pA pB pAB pD r : F) : Prop :=
  C ≠ As * Bs ∧ C + r * (d + pD) + r ^ 2 * pAB - (As + r * pA) * (Bs + r * pB) = 0

/-- **The last `alpha` is bad**: the two claims' errors are not both zero, and their combination
vanishes. -/
def AlphaBad (eA eB alpha : F) : Prop := (eA ≠ 0 ∨ eB ≠ 0) ∧ eA + alpha * eB = 0

variable [Fintype F] [DecidableEq F]

/-- **A filter carried by an injection into a filter** has at most its size. -/
theorem card_filter_le_of_embedding {α β : Type} [Fintype α] [Fintype β] (g : α ↪ β)
    (P : α → Prop) (R : β → Prop) [DecidablePred P] [DecidablePred R] (h : ∀ a, P a → R (g a)) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter R).card := by
  rw [← Finset.card_map g]
  refine Finset.card_le_card fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

/-- The later weights point as a function on `Option (Fin n)`: `alpha` at `none`. -/
def PointWeights.optionEquiv (n : ℕ) : PointWeights F n ≃ (Option (Fin n) → F) where
  toFun w o := o.elim w.alpha w.rho
  invFun f := ⟨f none, fun k => f (some k)⟩
  left_inv _ := rfl
  right_inv f := funext fun o => by cases o <;> rfl

/-- The first weights point as a function on `Out ⊕ Fin n`. -/
def FirstWeights.sumEquiv (Out : Type) (n : ℕ) : FirstWeights F Out n ≃ (Out ⊕ Fin n → F) where
  toFun w := Sum.elim w.out w.rho
  invFun f := ⟨f ∘ Sum.inl, f ∘ Sum.inr⟩
  left_inv _ := rfl
  right_inv f := funext fun s => by cases s <;> rfl

/-! ### The counts -/

/-- At most `1/|F|` of the first weights points are bad. -/
theorem card_weightsBad_le {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ} (v : Out → F)
    (ε : Fin n → F) [DecidablePred (WeightsBad v ε)] :
    ((Finset.univ.filter (WeightsBad v ε)).card : ℝ≥0) ≤
      (1 / Fintype.card F : ℝ≥0) * Fintype.card (FirstWeights F Out n) := by
  classical
  let E : Out ⊕ Fin n → F := Sum.elim v ε
  by_cases hE : ∃ k, E k ≠ 0
  · obtain ⟨k₀, hk⟩ := hE
    have hle := card_filter_le_of_embedding (FirstWeights.sumEquiv (F := F) Out n).toEmbedding
      (WeightsBad v ε) (fun u : Out ⊕ Fin n → F => 0 + ∑ s, u s * E s = 0) fun w hw => by
        refine Eq.trans ?_ hw.2
        rw [zero_add, Fintype.sum_sum_type]
        rfl
    rw [Fintype.card_congr (FirstWeights.sumEquiv (F := F) Out n)]
    exact (Nat.cast_le.mpr hle).trans (card_affine_le 0 E k₀ hk)
  · push Not at hE
    have hempty : Finset.univ.filter (WeightsBad v ε) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun w _ hw => ?_
      rcases hw.1 with ⟨o, ho⟩ | ⟨k, hk⟩
      · exact ho (hE (Sum.inl o))
      · exact hk (hE (Sum.inr k))
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- At most `2/|F|` of the later weights points are bad. -/
theorem card_pointBad_le {n : ℕ} (eA eB : F) (ε : Fin n → F) [DecidablePred (PointBad eA eB ε)] :
    ((Finset.univ.filter (PointBad eA eB ε)).card : ℝ≥0) ≤
      (2 / Fintype.card F : ℝ≥0) * Fintype.card (PointWeights F n) := by
  classical
  let E : Option (Fin n) → F := fun o => o.elim eB ε
  by_cases hE : ∃ k, E k ≠ 0
  · obtain ⟨k₀, hk⟩ := hE
    have hle := card_filter_le_of_embedding (PointWeights.optionEquiv (F := F) n).toEmbedding
      (PointBad eA eB ε) (fun u : Option (Fin n) → F => eA + ∑ s, u s * E s = 0) fun w hw => by
        refine Eq.trans ?_ hw.2
        rw [Fintype.sum_option, ← add_assoc]
        rfl
    rw [Fintype.card_congr (PointWeights.optionEquiv (F := F) n)]
    refine (Nat.cast_le.mpr hle).trans ((card_affine_le eA E k₀ hk).trans ?_)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (by positivity)
  · push Not at hE
    have hB : eB = 0 := hE none
    have hε : ∀ k, ε k = 0 := fun k => hE (some k)
    have hempty : Finset.univ.filter (PointBad eA eB ε) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun w _ hw => ?_
      have hsum : ∑ k, w.rho k * ε k = 0 := Finset.sum_eq_zero fun k _ => by simp [hε k]
      have hA : eA = 0 := by simpa [hB, hsum] using hw.2
      rcases hw.1 with h | h | ⟨k, hk⟩
      · exact h hA
      · exact h hB
      · exact hk (hε k)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

omit [Fintype F] [DecidableEq F] in
/-- **At most `2/|Ch|` terminal challenges are bad**, for `Ch` embedded in the field: the terminal
row at `(A*, B*)` is a quadratic in `r` whose constant term `C − A* B*` is nonzero. -/
theorem card_terminalBad_le {Ch : Type} [Fintype Ch] (e : Ch ↪ F) (C As Bs d pA pB pAB pD : F)
    [DecidablePred fun r : Ch => TerminalBad C As Bs d pA pB pAB pD (e r)] :
    ((Finset.univ.filter fun r : Ch => TerminalBad C As Bs d pA pB pAB pD (e r)).card : ℝ≥0) ≤
      (2 / Fintype.card Ch : ℝ≥0) * Fintype.card Ch := by
  by_cases hC : C = As * Bs
  · have hempty : (Finset.univ.filter fun r : Ch => TerminalBad C As Bs d pA pB pAB pD (e r)) =
        ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 hC
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · refine card_roots_le e (Polynomial.C (pAB - pA * pB) * Polynomial.X ^ 2 +
        Polynomial.C (d + pD - As * pB - Bs * pA) * Polynomial.X + Polynomial.C (C - As * Bs))
      (quadratic_ne_zero _ _ _ (sub_ne_zero.mpr hC)) Polynomial.natDegree_quadratic_le _
      fun r h => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linear_combination h.2

/-- At most `1/|F|` of the last `alpha`s are bad. -/
theorem card_alphaBad_le (eA eB : F) [DecidablePred (AlphaBad eA eB)] :
    ((Finset.univ.filter (AlphaBad eA eB)).card : ℝ≥0) ≤
      (1 / Fintype.card F : ℝ≥0) * Fintype.card F := by
  have hF : (Fintype.card F : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [one_div, inv_mul_cancel₀ hF, ← Nat.cast_one, Nat.cast_le]
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  by_cases hB : eB = 0
  · have hA : eA = 0 := by simpa [hB] using hx'.2
    exact ((hx'.1.resolve_right fun h => h hB) hA).elim
  · exact mul_right_cancel₀ hB (add_left_cancel (hx'.2.trans hy'.2.symm))

end GordieHowe.GKR.SingleHand
