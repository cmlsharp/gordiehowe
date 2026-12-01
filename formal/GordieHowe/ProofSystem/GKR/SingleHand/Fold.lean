-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Layer
public import GordieHowe.ProofSystem.GKR.SingleHand.QuadRound
public import GordieHowe.Model.IOP.Rounds

@[expose] public section

/-!
# Tables folded low bit first, in the monomial basis

The single-hand rounds (`lib/sumcheck/single_hand.h`, `fold`) fold a table `t` on
`Fin (2 ^ (k + 1))` at the challenge `z` into `t[2i] + z t[2i+1]` (`foldLow`), the entry pairs
`2i`, `2i + 1` (`evenIdx`, `oddIdx`) splitting every sum (`sum_pairs`). After all rounds a table
is the scalar `foldAll z t = Σ_m mm[m] t[m]` with the monomial weights `mm = monomial z`
(`foldAll_eq`). For two tables `q`, `w` the round polynomial `pairPoly q w` has degree at most
two, the single-hand rule reads `Σ q w` from it (`read_pairPoly`), and its value at `z` is the
sum of the folded tables' products (`eval_pairPoly`).
-/

namespace GordieHowe.GKR.SingleHand

open Polynomial hiding monomial
open IOP (evenIdx oddIdx foldLow foldAll sum_range_pairs sum_pairs sum_pow_zero')

variable {F : Type} [Field F]

/-! ### Folds -/

/-- The monomial weight of an even entry. -/
theorem monomial_evenIdx {k : ℕ} (z : Fin (k + 1) → F) (i : Fin (2 ^ k)) :
    monomial z (evenIdx i) = monomial (Fin.tail z) i := by
  have h2 : 2 * i.val / 2 = i.val := by omega
  simp only [monomial, Fin.prod_univ_succ, evenIdx, Fin.val_zero, Fin.val_succ,
    Nat.testBit_add_one, h2, Nat.testBit_zero, Nat.mul_mod_right, Fin.tail]
  simp

/-- The monomial weight of an odd entry. -/
theorem monomial_oddIdx {k : ℕ} (z : Fin (k + 1) → F) (i : Fin (2 ^ k)) :
    monomial z (oddIdx i) = z 0 * monomial (Fin.tail z) i := by
  have h2 : (2 * i.val + 1) / 2 = i.val := by omega
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  simp only [monomial, Fin.prod_univ_succ, oddIdx, Fin.val_zero, Fin.val_succ,
    Nat.testBit_add_one, h2, Nat.testBit_zero, h1, Fin.tail]
  simp

/-- **A fully folded table is its sum against the monomial weights.** -/
theorem foldAll_eq : (k : ℕ) → (z : Fin k → F) → (t : Fin (2 ^ k) → F) →
    foldAll k z t = ∑ m, monomial z m * t m
  | 0, z, t => by
    rw [sum_pow_zero', foldAll]
    simp [monomial]
  | k + 1, z, t => by
    rw [foldAll, foldAll_eq k, sum_pairs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [monomial_evenIdx, monomial_oddIdx, foldLow]
    ring

/-! ### The round polynomial of two tables -/

/-- **The round polynomial of two tables**: `Σ_i (q[2i] + X q[2i+1]) (w[2i] + X w[2i+1])`, by its
coefficients. -/
noncomputable def pairPoly {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) : F[X] :=
  C (∑ i, q (oddIdx i) * w (oddIdx i)) * X ^ 2 +
    C (∑ i, (q (evenIdx i) * w (oddIdx i) + q (oddIdx i) * w (evenIdx i))) * X +
    C (∑ i, q (evenIdx i) * w (evenIdx i))

/-- The round polynomial has degree at most two. -/
theorem natDegree_pairPoly {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) : (pairPoly q w).natDegree ≤ 2 :=
  natDegree_quadratic_le

/-- `p(0) + [X²] p` of a quadratic in coefficient form. -/
theorem coeff_zero_add_coeff_two (a b c : F) :
    (C a * X ^ 2 + C b * X + C c).coeff 0 + (C a * X ^ 2 + C b * X + C c).coeff 2 = c + a := by
  rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C_mul_X, coeff_C, coeff_C]
  simp

/-- The single-hand rule reads `p(0) + [X²] p`. -/
theorem shRule_read (p : F[X]) : (shRule F).read p = p.coeff 0 + p.coeff 2 :=
  rfl

/-- **The single-hand rule reads the sum of the tables' products** from the round polynomial. -/
theorem read_pairPoly {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) :
    (shRule F).read (pairPoly q w) = ∑ m, q m * w m := by
  rw [shRule_read, pairPoly, coeff_zero_add_coeff_two, sum_pairs, ← Finset.sum_add_distrib]

/-- **The round polynomial at `z`** is the sum of the folded tables' products. -/
theorem eval_pairPoly {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) (z : F) :
    (pairPoly q w).eval z = ∑ i, foldLow z q i * foldLow z w i := by
  simp only [pairPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [foldLow]
  ring

/-- **The sum of the folded tables' products after the first fold** reduces the claim. -/
theorem sum_foldLow {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) (z : F) :
    ∑ i, foldLow z q i * foldLow z w i = (pairPoly q w).eval z :=
  (eval_pairPoly q w z).symm

end GordieHowe.GKR.SingleHand
