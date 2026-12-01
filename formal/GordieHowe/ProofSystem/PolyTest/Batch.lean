-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.BerlekampWelch
public import GordieHowe.Foundations.ReedSolomon.Decoder

@[expose] public section

/-!
# Polynomial batching of interleaved Reed–Solomon rows

Rows `W : RSCode.Matrix F M N` on the evaluation points `C.D` of a code `C`, a mask row
`g : Fin N → F`, and a **polynomial batching challenge** `B : Fin M → Fin (s + 1) → F`: row `i`
gets the polynomial of degree `≤ s` with coefficients `B i`. The batched word is
`g + Σ_i B_i(x) · W_i` (`batched`); a response is a polynomial of degree `< k + s`, and the
columns where it agrees with the batched word form the agreement set (`agreement`).

The **shift codimension** of the rows on a column set `T` (`shiftCodim`) is the number of
independent linear conditions that "the batched word of the rows (without mask) agrees with a
polynomial of degree `< k + s` on `T`" imposes on the `M · (s + 1)` challenge coefficients. It
counts the shifts `X ^ e · W_i`, `e ≤ s`, not only the rows: it is not the row-space rank of an
error matrix.

**Rank-bad challenges** (`RankBad`): those consistent on some set of `k + 2s + 1` columns of shift
codimension above `s`. Their count and the low shift codimension outside them are in
`GordieHowe.ProofSystem.PolyTest.RankBad`.
-/

namespace GordieHowe.PolyTest

open Polynomial
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)

variable {F : Type} [Field F] {N M : ℕ}

/-- **The batched word** of the rows `W` with mask `g` at the polynomial challenge `B`: at
column `j`, `g j + Σ_i B_i(x_j) · W i j`, with `B_i` the polynomial with coefficients `B i`. -/
def batched (C : RSCode F N) {s : ℕ} (W : RSCode.Matrix F M N) (g : Fin N → F)
    (B : Fin M → Fin (s + 1) → F) (j : Fin N) : F :=
  g j + ∑ i, evalCoeffs (B i) (C.D j) * W i j

/-- **The agreement set** of the batched word with the response `H` (the coefficients of a
polynomial of degree `< k + s`): the columns where they are equal. -/
def agreement [DecidableEq F] (C : RSCode F N) {s : ℕ} (W : RSCode.Matrix F M N) (g : Fin N → F)
    (B : Fin M → Fin (s + 1) → F) (H : Fin (C.k + s) → F) : Finset (Fin N) :=
  Finset.univ.filter fun j => batched C W g B j = evalCoeffs H (C.D j)

/-- **The batched word agrees on `T` with a polynomial of degree `< k + s`**. -/
def Consistent (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N) (g : Fin N → F)
    (T : Finset (Fin N)) (B : Fin M → Fin (s + 1) → F) : Prop :=
  ∃ p : F[X], p.degree < (C.k + s : ℕ) ∧ ∀ j ∈ T, batched C W g B j = p.eval (C.D j)

/-- **The consistent challenges** on `T`: the challenges whose batched word without mask agrees
on `T` with a polynomial of degree `< k + s`, a subspace of the challenge coefficients. -/
noncomputable def consistentSpace (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (T : Finset (Fin N)) : Submodule F (Fin M → Fin (s + 1) → F) where
  carrier := {B | Consistent C s W 0 T B}
  zero_mem' := ⟨0, by simp [Polynomial.degree_zero], fun j _ => by
    simp [batched, RSCode.BerlekampWelch.evalCoeffs]⟩
  add_mem' := by
    rintro B B' ⟨p, hp, hpj⟩ ⟨p', hp', hpj'⟩
    refine ⟨p + p', (Polynomial.degree_add_le _ _).trans_lt (max_lt hp hp'), fun j hj => ?_⟩
    simp only [batched, Pi.zero_apply, zero_add] at hpj hpj' ⊢
    rw [Polynomial.eval_add, ← hpj j hj, ← hpj' j hj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RSCode.BerlekampWelch.evalCoeffs, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a B ⟨p, hp, hpj⟩
    refine ⟨a • p, (Polynomial.degree_smul_le _ _).trans_lt hp, fun j hj => ?_⟩
    simp only [batched, Pi.zero_apply, zero_add] at hpj ⊢
    rw [Polynomial.eval_smul, ← hpj j hj, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RSCode.BerlekampWelch.evalCoeffs, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum]
    ring

/-- **The shift codimension** of the rows on `T`: `M · (s + 1)` minus the dimension of the
consistent challenges. It counts the shifts `X ^ e · W_i` for `e ≤ s`. -/
noncomputable def shiftCodim (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (T : Finset (Fin N)) : ℕ :=
  M * (s + 1) - Module.finrank F (consistentSpace C s W T)

/-- **The rank-bad challenges**: consistent (with the mask `g`) on some set of `k + 2s + 1`
columns on which the rows have shift codimension above `s`. They depend on the rows and the mask
only. -/
def RankBad (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N) (g : Fin N → F)
    (B : Fin M → Fin (s + 1) → F) : Prop :=
  ∃ T : Finset (Fin N), T.card = C.k + 2 * s + 1 ∧ s < shiftCodim C s W T ∧
    Consistent C s W g T B

/-- A response's agreement set is a consistent set of its challenge. -/
theorem consistent_agreement [DecidableEq F] (C : RSCode F N) {s : ℕ} (W : RSCode.Matrix F M N)
    (g : Fin N → F) (B : Fin M → Fin (s + 1) → F) (H : Fin (C.k + s) → F) :
    Consistent C s W g (agreement C W g B H) B :=
  ⟨ofCoeffs H, RSCode.BerlekampWelch.degree_ofCoeffs_lt H, fun j hj => by
    rw [RSCode.BerlekampWelch.eval_ofCoeffs]
    exact (Finset.mem_filter.mp hj).2⟩

end GordieHowe.PolyTest
