-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticProtocol
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.SelectorFree

@[expose] public section

/-!
# Selector-free degree-four rounds

The V2 `field_skip.h::rows_of` update is `c += Σ_d (s^(d+1)-ρ) q_d`.
The proof below uses the native four-coefficient message and the existing
weighted true-round polynomial, whose read is `(1-ρ)g(0)+ρg(1)`.
-/

namespace GordieHowe.BatchedZerocheck.Quartic

open Polynomial Sumcheck GKR.LayerSumcheck
open GordieHowe.BatchedZerocheck.Linear
open scoped NNReal Classical

variable {K : Type} [Field K] {n : ℕ}

/-- The exact V2 selector-free update for a four-coefficient round. -/
def step (ρ s c : K) (q : Fin 4 → K) : K :=
  c + (s-ρ)*q 0 + (s^2-ρ)*q 1 + (s^3-ρ)*q 2 + (s^4-ρ)*q 3

/-- The degree-four response polynomial fixed before `s`. -/
noncomputable def implied (ρ c : K) (q : Fin 4 → K) : K[X] :=
  Polynomial.C (c - ρ * (q 0 + q 1 + q 2 + q 3)) +
    Polynomial.C (q 0) * (Polynomial.X : K[X]) +
    Polynomial.C (q 1) * (Polynomial.X : K[X])^2 +
    Polynomial.C (q 2) * (Polynomial.X : K[X])^3 +
    Polynomial.C (q 3) * (Polynomial.X : K[X])^4

theorem implied_eval (ρ c : K) (q : Fin 4 → K) (s : K) :
    (implied ρ c q).eval s = step ρ s c q := by
  simp only [implied, step, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem implied_read (ρ c : K) (q : Fin 4 → K) :
    (1 - ρ) * (implied ρ c q).eval 0 + ρ * (implied ρ c q).eval 1 = c := by
  simp only [implied, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num
  ring

theorem implied_natDegree_le (ρ c : K) (q : Fin 4 → K) :
    (implied ρ c q).natDegree ≤ 4 := by
  unfold implied
  compute_degree

/-- The existing selector-free true round has degree at most four for a
summand with per-variable degree at most four. -/
theorem trueRound_natDegree_le (f : MvPolynomial (Fin n) K)
    (hf : ∀ v, f.degreeOf v ≤ 4) (ρ s : Fin n → K) (i : Fin n) :
    (sfTrueRound f ρ s i).natDegree ≤ 4 := by
  refine (round_degree _ _ _ _).trans ((MvPolynomial.degreeOf_mul_le i _ _).trans ?_)
  rw [degreeOf_eqSuffix_succ, add_zero]
  exact hf i

/-- Native running claims after each selector-free degree-four round. -/
def claims (init : K) (ρ : Fin n → K) (q : Fin n → Fin 4 → K)
    (s : Fin n → K) : Fin (n+1) → K :=
  fun j => Fin.induction (motive := fun _ => K) init
    (fun i c => step (ρ i) (s i) c (q i)) j

@[simp] theorem claims_zero (init : K) (ρ : Fin n → K)
    (q : Fin n → Fin 4 → K) (s : Fin n → K) : claims init ρ q s 0 = init := rfl

@[simp] theorem claims_succ (init : K) (ρ : Fin n → K)
    (q : Fin n → Fin 4 → K) (s : Fin n → K) (i : Fin n) :
    claims init ρ q s i.succ = step (ρ i) (s i) (claims init ρ q s i.castSucc) (q i) := rfl

/-- The claim before round `j` reads only earlier sent rounds and earlier
challenges. -/
theorem claims_congr (init : K) (ρ : Fin n → K)
    {q q' : Fin n → Fin 4 → K} {s s' : Fin n → K}
    (j : Fin (n+1)) (hq : ∀ i, i.val < j.val → q i = q' i)
    (hs : ∀ i, i.val < j.val → s i = s' i) :
    claims init ρ q s j = claims init ρ q' s' j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [claims_succ, claims_succ,
      hq i (by simp only [Fin.val_succ]; omega),
      hs i (by simp only [Fin.val_succ]; omega)]
    congr 1
    exact ih (fun l hl => hq l (by simp only [Fin.val_castSucc, Fin.val_succ] at hl ⊢; omega))
      (fun l hl => hs l (by simp only [Fin.val_castSucc, Fin.val_succ] at hl ⊢; omega))

/-- A false claim becomes the true claim only when the sampled `s_i` is a
root of the sent response minus the true weighted round. -/
noncomputable def roundEvent (f : MvPolynomial (Fin n) K)
    (hf : ∀ v, f.degreeOf v ≤ 4) (init : K)
    (ρ : Fin n → K) (q : Fin n → Fin 4 → K) (s : Fin n → K)
    (i : Fin n) : ChallengeEvent K where
  poly := implied (ρ i) (claims init ρ q s i.castSucc) (q i) - sfTrueRound f ρ s i
  deg := 4
  natDegree_le := (natDegree_sub_le _ _).trans
    (max_le (implied_natDegree_le _ _ _) (trueRound_natDegree_le f hf ρ s i))

/-- The event at `s_i` has a polynomial fixed by the transcript prefix
through the coefficient message of round `i`. -/
theorem roundEvent_poly_congr (f : MvPolynomial (Fin n) K)
    (hf : ∀ v, f.degreeOf v ≤ 4) (init : K) (ρ : Fin n → K)
    {q q' : Fin n → Fin 4 → K} {s s' : Fin n → K} (i : Fin n)
    (hq : ∀ l, l ≤ i → q l = q' l)
    (hs : ∀ l, l < i → s l = s' l) :
    (roundEvent f hf init ρ q s i).poly =
      (roundEvent f hf init ρ q' s' i).poly := by
  have hclaim := claims_congr init ρ i.castSucc
    (fun l hl => hq l (le_of_lt (by simpa using hl)))
    (fun l hl => hs l (by simpa using hl))
  change implied (ρ i) (claims init ρ q s i.castSucc) (q i) - sfTrueRound f ρ s i =
    implied (ρ i) (claims init ρ q' s' i.castSucc) (q' i) - sfTrueRound f ρ s' i
  rw [hclaim, hq i le_rfl]
  congr 1
  unfold sfTrueRound Sumcheck.Coefficient.trueRound
  rw [Sumcheck.Coefficient.prefixPoint_congr (i := i.val) (fun l hl => hs l hl)]

/-- A replacement challenge at round `i` is tested against one fixed
degree-four polynomial. This is the local causal count needed by RBR. -/
theorem roundEvent_count [Fintype K] (f : MvPolynomial (Fin n) K)
    (hf : ∀ v, f.degreeOf v ≤ 4) (init : K)
    (ρ : Fin n → K) (q : Fin n → Fin 4 → K) (s : Fin n → K) (i : Fin n) :
    ((Finset.univ.filter fun z : K =>
      (roundEvent f hf init ρ q (Function.update s i z) i).BadAt z).card : ℝ≥0) ≤
      (4 / Fintype.card K : ℝ≥0) * Fintype.card K := by
  classical
  have he (z : K) :
      (roundEvent f hf init ρ q (Function.update s i z) i).poly =
        (roundEvent f hf init ρ q s i).poly := by
    apply roundEvent_poly_congr f hf init ρ i (fun l _ => rfl)
    intro l hl
    exact Function.update_of_ne (ne_of_lt hl) z s
  have hfilter :
      (Finset.univ.filter fun z : K =>
        (roundEvent f hf init ρ q (Function.update s i z) i).BadAt z) =
      (Finset.univ.filter (roundEvent f hf init ρ q s i).BadAt) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [ChallengeEvent.BadAt, he z]
  rw [hfilter]
  simpa only [roundEvent, Nat.cast_ofNat] using
    (roundEvent f hf init ρ q s i).card_filter_badAt_le

/-- Degree-four selector-free soundness from the actual running-claim
recurrence. This is the round portion of the V2 phase. -/
theorem sound (f : MvPolynomial (Fin n) K)
    (hf : ∀ v, f.degreeOf v ≤ 4) (init : K)
    (ρ : Fin n → K) (q : Fin n → Fin 4 → K) (s : Fin n → K)
    (hfinal : claims init ρ q s (Fin.last n) = MvPolynomial.eval s f) :
    init = sfTrueClaim f ρ s 0 ∨
      ∃ i, (roundEvent f hf init ρ q s i).BadAt (s i) := by
  have key : ∀ j : Fin (n+1), claims init ρ q s j = sfTrueClaim f ρ s j ∨
      ∃ i, (roundEvent f hf init ρ q s i).BadAt (s i) := by
    intro j
    induction j using Fin.reverseInduction with
    | last => exact Or.inl (hfinal.trans (sfTrueClaim_last f ρ s).symm)
    | cast i ih =>
      rcases ih with hs | hb
      · by_cases hc : claims init ρ q s i.castSucc = sfTrueClaim f ρ s i.castSucc
        · exact Or.inl hc
        · refine Or.inr ⟨i, ?_, ?_⟩
          · intro hz
            have he : implied (ρ i) (claims init ρ q s i.castSucc) (q i) =
                sfTrueRound f ρ s i := sub_eq_zero.mp hz
            apply hc
            rw [← sfRule_read_trueRound f ρ s i, sfRule_read, ← he, implied_read]
          · change (implied (ρ i) (claims init ρ q s i.castSucc) (q i) -
                sfTrueRound f ρ s i).eval (s i) = 0
            rw [eval_sub, sub_eq_zero, implied_eval, ← claims_succ,
              sfTrueRound_eval, hs]
      · exact Or.inr hb
  simpa using key 0

end GordieHowe.BatchedZerocheck.Quartic
