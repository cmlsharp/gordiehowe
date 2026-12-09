-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.RowDistance
public import GordieHowe.ProofSystem.PolyTest.Fold

@[expose] public section

/-!
# A lower bound on exceptional multilinear row-fold challenges

Choose e+1 columns. At each chosen column j place −D[j] in the lower
half of the rows and 1−D[j] in the upper half. The other columns are
zero. The fold at r is r[0]−D[j] on the chosen set. Each of its e+1
distinct roots moves the word inside radius e of the zero polynomial.
This is a count for the proximity transition, before column sampling.
-/

namespace GordieHowe.Folding.SwitchRadius

open Finset Polynomial RSCode
open scoped Classical
open PolyTest.Fold (ofHalves lo hi mle)

variable {K : Type} [Field K] {N : ℕ}

def row (C : RSCode K N) (T : Finset (Fin N)) (t : K) (j : Fin N) : K :=
  if j ∈ T then t - C.D j else 0

/-- An interleaving of 2^(v+1) rows. Taking v=3 yields the 16-row switch. -/
def table (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ) : Matrix K (2^(v+1)) N :=
  fun m j => ofHalves (fun _ : Fin (2^v) => row C T 0 j) (fun _ => row C T 1 j) m

theorem fold_table (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ)
    (r : Fin (v+1) → K) (j : Fin N) :
    mle (fun m => table C T v m j) r = row C T (r 0) j := by
  rw [PolyTest.Fold.mle_fold]
  have heq : PolyTest.Fold.fold (r 0) (fun m => table C T v m j) =
      (fun _ : Fin (2^v) => row C T (r 0) j) := by
    funext m
    simp only [PolyTest.Fold.fold, table, PolyTest.Fold.ofHalves_lo, PolyTest.Fold.ofHalves_hi]
    by_cases h : j ∈ T
    · simp only [row, h, ite_true]; ring
    · simp [row, h]
  rw [heq, PolyTest.Fold.mle_const]

theorem zero_errors (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ) :
    columnErrors C (table C T v) (fun _ => 0) = T := by
  ext j
  rw [mem_columnErrors]
  constructor
  · rintro ⟨r, hr⟩
    by_contra hj
    apply hr
    simp [table, ofHalves, row, hj]
  · intro hj
    let i : Fin (2^v) := ⟨0, pow_pos (by decide) _⟩
    by_cases hzero : C.D j = 0
    · exact ⟨hi i, by simp [table, row, hj, hzero]⟩
    · exact ⟨lo i, by simp [table, row, hj, hzero]⟩

/-- Even though the zero matrix misses only one more column than the
budget, no other degree-bounded matrix can account for the committed word. -/
theorem no_nearby (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ)
    (hT : T.card = C.e + 1) (hgap : 2 * (C.e + 1) + C.k ≤ N) :
    ¬ ∃ fs, Nearby C (table C T v) fs := by
  rintro ⟨fs, hf⟩
  let C' := codeWithRadius C (C.e+1) hgap
  have hzero : Nearby C' (table C T v) (fun _ => 0) := by
    constructor
    · intro i
      change (0 : K[X]).natDegree < C.k
      simpa using C.k_pos
    · change (columnErrors C (table C T v) (fun _ => 0)).card ≤ C.e+1
      rw [zero_errors, hT]
  have hf' : Nearby C' (table C T v) fs :=
    ⟨hf.degree, hf.close.trans (Nat.le_succ C.e)⟩
  have heq := nearby_unique hf' hzero
  have hc := hf.close
  rw [heq, zero_errors, hT] at hc
  omega

/-- At the challenge of column i the folded word has exactly T\{i} as its
errors relative to zero. The other fold coordinates may be chosen freely. -/
theorem error_set_at_root (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ)
    (r : Fin (v+1) → K) (i : Fin N) (hr : r 0 = C.D i) :
    errorSet C (fun j => mle (fun m => table C T v m j) r) 0 = T.erase i := by
  ext j
  simp only [mem_errorSet, fold_table, hr, Polynomial.eval_zero, row, Finset.mem_erase]
  by_cases hj : j ∈ T
  · simp only [hj, ite_true, and_true, sub_ne_zero, ne_eq, C.D_injective.eq_iff]
    exact ne_comm
  · simp [hj]

/-- At least e+1 distinct values of the first coordinate yield a nearby
polynomial for *every* choice of the remaining fold coordinates. -/
theorem exceptional_roots (C : RSCode K N) (T : Finset (Fin N)) (v : ℕ)
    (hT : T.card = C.e + 1) :
    ∃ roots : Finset K, roots.card = C.e + 1 ∧
      ∀ r : Fin (v+1) → K, r 0 ∈ roots →
        errorCount C (fun j => mle (fun m => table C T v m j) r) 0 ≤ C.e := by
  refine ⟨T.image C.D, (card_image_of_injective _ C.D_injective).trans hT, ?_⟩
  intro r hr
  obtain ⟨i, hi, heq⟩ := mem_image.mp hr
  rw [errorCount, error_set_at_root C T v r i heq.symm, card_erase_of_mem hi, hT]
  omega

/-- A frequent proximity split at radius e cannot charge each fold's
far-to-near transition fewer than e+1 field values, even using 16 rows. -/
theorem sixteen_row_lower_bound (C : RSCode K N) (hgap : 2 * (C.e+1) + C.k ≤ N) :
    ∃ U : Matrix K 16 N, (¬ ∃ fs, Nearby C U fs) ∧
      ∃ roots : Finset K, roots.card = C.e + 1 ∧
        ∀ r : Fin 4 → K, r 0 ∈ roots →
          errorCount C (fun j => mle (fun m => U m j) r) 0 ≤ C.e := by
  have hN : C.e+1 ≤ (univ : Finset (Fin N)).card := by simp; omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq hN
  exact ⟨table C T 3, no_nearby C T 3 hT hgap, exceptional_roots C T 3 hT⟩

end GordieHowe.Folding.SwitchRadius
