-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Gap

@[expose] public section

/-!
# Decoding a row on a column set

A word read on the columns of a set `U`, in increasing order, is decoded with up to `s` errors by
Berlekamp–Welch (`RSCode.BerlekampWelch.decode`) at the points `C.D` of those columns
(`decodeOn`), when `U` has at least `k + 2s + 1` columns. A polynomial of degree `< k` that
agrees with the word on all but `s` columns of `U` is what it returns (`decodeOn_of_close`), and
it returns nothing when there is none (`decodeOn_eq_none_iff`).
-/

namespace GordieHowe.PolyTest

open Polynomial
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)

variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}

/-- **The columns of `U` in increasing order.** -/
def columnsOf (U : Finset (Fin N)) : Fin U.card ↪o Fin N :=
  U.orderEmbOfFin rfl

/-- Counting the columns of `U` through their increasing enumeration. -/
theorem card_filter_columnsOf (U : Finset (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (columnsOf U i)).card = (U.filter P).card := by
  rw [← Finset.card_map (columnsOf U).toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Finset.orderEmbOfFin_mem U rfl i, hi⟩
  · rintro ⟨hj, hP⟩
    refine ⟨(U.orderIsoOfFin rfl).symm ⟨j, hj⟩, ?_, ?_⟩ <;>
      simp [columnsOf, ← Finset.coe_orderIsoOfFin_apply, hP]

omit [DecidableEq F] in
/-- The points of the columns of `U` in increasing order are distinct. -/
theorem injective_columnsOf (C : RSCode F N) (U : Finset (Fin N)) :
    Function.Injective fun j => C.D (columnsOf U j) :=
  C.D_injective.comp (columnsOf U).injective

/-- A polynomial of degree `< k`, for `k > 0`, has natural degree `< k`. -/
theorem natDegree_lt_of_degree_lt {k : ℕ} (hk : 0 < k) {f : F[X]} (hf : f.degree < k) :
    f.natDegree < k := by
  by_cases h0 : f = 0
  · simp [h0, hk]
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hf

/-- **The word `w` decoded on `U` with up to `s` errors**: Berlekamp–Welch at the points of the
columns of `U` in increasing order, the coefficients of a polynomial of degree `< k`; `none` when
`U` has fewer than `k + 2s + 1` columns or no such polynomial is within `s` errors.

Running time: one Berlekamp–Welch decoding on `|U| ≤ N` points (Gaussian elimination,
`O(N³)` field operations) after sorting `U` (`O(N log N)` comparisons). This running time is
argued here, not proved in Lean. -/
def decodeOn (C : RSCode F N) (s : ℕ) (U : Finset (Fin N)) (w : Fin N → F) :
    Option (Fin C.k → F) :=
  if C.k + 2 * s + 1 ≤ U.card then
    RSCode.BerlekampWelch.decode (fun j => C.D (columnsOf U j)) C.k s
      (fun j => w (columnsOf U j))
  else none

/-- **Decoding returns the close polynomial**: if `f` has degree `< k` and agrees with `w` on all
but at most `s` columns of `U`, with `|U| ≥ k + 2s + 1`, the decoding of `w` on `U` is `f`'s
coefficients. -/
theorem decodeOn_of_close (C : RSCode F N) (s : ℕ) {U : Finset (Fin N)} {w : Fin N → F}
    (hU : C.k + 2 * s + 1 ≤ U.card) {f : F[X]} (hf : f.degree < C.k)
    (herr : (U.filter fun j => w j ≠ f.eval (C.D j)).card ≤ s) :
    decodeOn C s U w = some fun i : Fin C.k => f.coeff i := by
  have hf' := natDegree_lt_of_degree_lt C.k_pos hf
  simp only [decodeOn, hU, ↓reduceIte]
  rw [RSCode.BerlekampWelch.decode_eq_some_iff (injective_columnsOf C U)
    (by omega) C.k_pos, RSCode.BerlekampWelch.errorSet]
  simp only [RSCode.BerlekampWelch.evalCoeffs_coeff hf']
  rw [card_filter_columnsOf U fun j => w j ≠ f.eval (C.D j)]
  exact herr

/-- **A decoding is close**: the decoded polynomial agrees with `w` on all but at most `s`
columns of `U`. -/
theorem card_filter_ne_le_of_decodeOn (C : RSCode F N) (s : ℕ) {U : Finset (Fin N)}
    {w : Fin N → F} {c : Fin C.k → F} (h : decodeOn C s U w = some c) :
    (U.filter fun j => w j ≠ evalCoeffs c (C.D j)).card ≤ s := by
  unfold decodeOn at h
  split_ifs at h
  have := RSCode.BerlekampWelch.card_errorSet_le_of_decode_eq_some h
  rwa [RSCode.BerlekampWelch.errorSet,
    card_filter_columnsOf U fun j => w j ≠ evalCoeffs c (C.D j)] at this

/-- **Rows near the code decode on `U`**: if every row is a polynomial of degree `< k` outside a
common set of at most `s` columns of `U`, with `|U| ≥ k + 2s + 1`, every row decodes, to a
polynomial agreeing with it on all of `U` outside that set. -/
theorem decodeOn_of_nearCode (C : RSCode F N) (s : ℕ) {M : ℕ} {W : RSCode.Matrix F M N}
    {U : Finset (Fin N)} (hU : C.k + 2 * s + 1 ≤ U.card) (h : NearCode C s U W) :
    ∃ E ⊆ U, E.card ≤ s ∧ ∀ i, ∃ c, decodeOn C s U (W i) = some c ∧
      ∀ j ∈ U \ E, W i j = evalCoeffs c (C.D j) := by
  obtain ⟨E, hEU, hE, hW⟩ := h
  refine ⟨E, hEU, hE, fun i => ?_⟩
  obtain ⟨p, hp, hpj⟩ := hW i
  have herr : (U.filter fun j => W i j ≠ p.eval (C.D j)).card ≤ s := by
    refine (Finset.card_le_card fun j hj => ?_).trans hE
    obtain ⟨hjU, hne⟩ := Finset.mem_filter.mp hj
    by_contra hjE
    exact hne (hpj j (Finset.mem_sdiff.mpr ⟨hjU, hjE⟩))
  refine ⟨_, decodeOn_of_close C s hU hp herr, fun j hj => ?_⟩
  rw [RSCode.BerlekampWelch.evalCoeffs_coeff (natDegree_lt_of_degree_lt C.k_pos hp)]
  exact hpj j hj

/-- **Decoding fails exactly when no polynomial is close**: on `U` with `|U| ≥ k + 2s + 1`, no
polynomial of degree `< k` agrees with `w` on all but at most `s` columns of `U`. -/
theorem decodeOn_eq_none_iff (C : RSCode F N) (s : ℕ) {U : Finset (Fin N)} {w : Fin N → F}
    (hU : C.k + 2 * s + 1 ≤ U.card) :
    decodeOn C s U w = none ↔
      ¬ ∃ f : F[X], f.degree < C.k ∧ (U.filter fun j => w j ≠ f.eval (C.D j)).card ≤ s := by
  simp only [decodeOn, hU, ↓reduceIte]
  rw [RSCode.BerlekampWelch.decode_eq_none_iff (injective_columnsOf C U)
    (by omega) C.k_pos]
  refine not_congr ⟨fun ⟨f, hf⟩ => ⟨f, ?_, ?_⟩, fun ⟨f, hf, he⟩ => ⟨f, ?_, ?_⟩⟩
  · exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hf.degree)
  · rw [← card_filter_columnsOf U fun j => w j ≠ f.eval (C.D j)]
    exact hf.errors
  · exact natDegree_lt_of_degree_lt C.k_pos hf
  · rw [RSCode.BerlekampWelch.errs, card_filter_columnsOf U fun j => w j ≠ f.eval (C.D j)]
    exact he

end GordieHowe.PolyTest
