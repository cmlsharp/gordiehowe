-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.JohnsonAgreement

@[expose] public section

/-!
# An exact correlated-agreement step for a vector of RS rows

The same scalar challenge folds every row of a table. A scalar line certificate
applied separately to each coordinate gives an exact common agreement set for
the vector table outside the union of its exceptional sets. This costs one
factor of the number of remaining rows in the exceptional count. It is an
unconditional bridge from the existing, proved Johnson-radius certificate;
no independent row weights are sampled.

Four successive uses on a sixteen-row multilinear fold have row counts
`8 + 4 + 2 + 1 = 15`. This file proves the one-step statement. Transport of
the resulting candidate polynomials through all four steps, list
disambiguation and recursive protocol soundness are separate obligations.
-/

namespace GordieHowe.Folding.FoldedCodeLine

open Finset Polynomial ReedSolomon
open scoped Classical

variable {F : Type} [Field F] [Fintype F]
  {N : ℕ} {ι : Type} [Fintype ι] (C : RSCode F N) {A B : ℕ}

/-- A common set of columns on which every scalar row has the indicated
degree-bounded polynomial explanation. -/
def RowsAgree (U : ι → Fin N → F) (P : ι → F[X])
    (D : Finset (Fin N)) : Prop :=
  (∀ i, (P i).natDegree < C.k) ∧
    ∀ i, ∀ j ∈ D, (P i).eval (C.D j) = U i j

/-- The same affine challenge is used for every row. -/
def fold (U V : ι → Fin N → F) (t : F) : ι → Fin N → F :=
  fun i j => U i j + t * V i j

omit [Fintype F] in
/-- A scalar exact-agreement certificate lifts to a table with `|ι|` rows.
Outside at most `Fintype.card ι * B` challenge values, every candidate polynomial vector
agreeing on a common set `D` splits into two polynomial vectors that each
agree with the corresponding received table on that very same `D`. -/
theorem exists_exceptional_vector_line
    (hline : RSCode.LineCertificate C A (B : ℝ))
    (U V : ι → Fin N → F) :
    ∃ E : Finset F, E.card ≤ Fintype.card ι * B ∧
      ∀ t ∉ E, ∀ (P : ι → F[X]) (D : Finset (Fin N)),
        (∀ i, (P i).natDegree < C.k) → A ≤ D.card →
        (∀ i, ∀ j ∈ D, (P i).eval (C.D j) = fold U V t i j) →
        ∃ P₀ P₁ : ι → F[X],
          RowsAgree C U P₀ D ∧ RowsAgree C V P₁ D ∧
          ∀ i, P i = P₀ i + Polynomial.C t * P₁ i := by
  classical
  have hscalar : ∀ i : ι, ∃ E : Finset F, (E.card : ℝ) ≤ B ∧
      ∀ t ∉ E, ∀ P : F[X], P.degree < C.k →
        A ≤ (polynomialAgreementSet (RSCode.domain C)
          (fun j => U i j + t * V i j) P).card →
        ∃ P₀ P₁ : F[X], P₀.degree < C.k ∧ P₁.degree < C.k ∧
          P = P₀ + Polynomial.C t * P₁ ∧
          polynomialAgreementSet (RSCode.domain C)
            (fun j => U i j + t * V i j) P =
          commonPolynomialAgreementSet (RSCode.domain C) (U i) (V i) P₀ P₁ :=
    fun i => hline (U i) (V i)
  choose E hE hgood using hscalar
  let Eall : Finset F := univ.biUnion E
  have hEall : Eall.card ≤ Fintype.card ι * B := by
    have hcount : Eall.card ≤ ∑ i : ι, (E i).card := Finset.card_biUnion_le
    have hcountR : (Eall.card : ℝ) ≤ ∑ i : ι, ((E i).card : ℝ) := by
      exact_mod_cast hcount
    have hbound : (∑ i : ι, ((E i).card : ℝ)) ≤ ∑ _i : ι, (B : ℝ) := by
      exact Finset.sum_le_sum (fun i _ => hE i)
    have htotal : (∑ _i : ι, (B : ℝ)) = (Fintype.card ι * B : ℕ) := by simp
    exact_mod_cast hcountR.trans (hbound.trans_eq htotal)
  refine ⟨Eall, hEall, ?_⟩
  intro t ht P D hdegree hD hagree
  have hcomponent : ∀ i : ι, ∃ P₀ P₁ : F[X],
      P₀.degree < C.k ∧ P₁.degree < C.k ∧
      P i = P₀ + Polynomial.C t * P₁ ∧
      polynomialAgreementSet (RSCode.domain C)
        (fun j => U i j + t * V i j) (P i) =
      commonPolynomialAgreementSet (RSCode.domain C) (U i) (V i) P₀ P₁ := by
    intro i
    have hi : t ∉ E i := by
      intro hmem
      exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
    have hpdeg : (P i).degree < C.k :=
      (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hdegree i)
    have hsubset : D ⊆ polynomialAgreementSet (RSCode.domain C)
        (fun j => U i j + t * V i j) (P i) := by
      intro j hj
      exact (mem_polynomialAgreementSet ..).mpr (by simpa [fold] using hagree i j hj)
    exact hgood i t hi (P i) hpdeg (hD.trans (Finset.card_le_card hsubset))
  choose P₀ P₁ hp₀ hp₁ heq hset using hcomponent
  have hrows (W : ι → Fin N → F) (Q : ι → F[X])
      (hdeg : ∀ i, (Q i).degree < C.k)
      (hselect : ∀ i, ∀ j ∈ D, (Q i).eval (C.D j) = W i j) :
      RowsAgree C W Q D := by
    refine ⟨?_, hselect⟩
    intro i
    by_cases hz : Q i = 0
    · simp [hz, C.k_pos]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).2 (hdeg i)
  have hboth : ∀ i, ∀ j ∈ D,
      (P₀ i).eval (C.D j) = U i j ∧ (P₁ i).eval (C.D j) = V i j := by
    intro i j hj
    have hmem : j ∈ polynomialAgreementSet (RSCode.domain C)
        (fun j => U i j + t * V i j) (P i) :=
      (mem_polynomialAgreementSet ..).mpr (by simpa [fold] using hagree i j hj)
    rw [hset i] at hmem
    simpa only [mem_commonPolynomialAgreementSet, RSCode.domain_apply] using hmem
  exact ⟨P₀, P₁,
    hrows U P₀ hp₀ (fun i j hj => (hboth i j hj).1),
    hrows V P₁ hp₁ (fun i j hj => (hboth i j hj).2), heq⟩

/-- A table has a common set of at least `A` columns explained by codeword rows. -/
def HasAgreement (U : ι → Fin N → F) : Prop :=
  ∃ D : Finset (Fin N), A ≤ D.card ∧ ∃ P : ι → F[X], RowsAgree C U P D

/-- Fold pairs of rows using the actual one-coordinate MLE weights. -/
def foldPair (T : Bool → ι → Fin N → F) (t : F) : ι → Fin N → F :=
  fun i j => (1 - t) * T false i j + t * T true i j

/-- If the parent pair has no common `A`-column RS explanation, at most
`|ι| * B` scalar challenges make the actual one-coordinate fold have one.
The candidate polynomial table may depend on the challenge. -/
theorem far_pair_count (hline : RSCode.LineCertificate C A (B : ℝ))
    (T : Bool → ι → Fin N → F)
    (hfar : ¬ HasAgreement C (A := A) (fun bi : Bool × ι => T bi.1 bi.2)) :
    (univ.filter fun t : F => HasAgreement C (A := A) (foldPair T t)).card ≤
      Fintype.card ι * B := by
  classical
  let U : ι → Fin N → F := T false
  let V : ι → Fin N → F := fun i j => T true i j - T false i j
  obtain ⟨E, hE, hgood⟩ := exists_exceptional_vector_line C hline U V
  apply (Finset.card_le_card ?_).trans hE
  intro t ht
  by_contra htE
  obtain ⟨D, hD, P, ⟨hpdeg, hpagree⟩⟩ := (Finset.mem_filter.mp ht).2
  have hfold : ∀ i, ∀ j ∈ D,
      (P i).eval (C.D j) = fold U V t i j := by
    intro i j hj
    rw [hpagree i j hj]
    simp [foldPair, fold, U, V]
    ring
  obtain ⟨P₀, P₁, hP₀, hP₁, _⟩ := hgood t htE P D hpdeg hD hfold
  apply hfar
  refine ⟨D, hD, ?_⟩
  let Q : Bool × ι → F[X] := fun bi => if bi.1 then P₀ bi.2 + P₁ bi.2 else P₀ bi.2
  refine ⟨Q, ?_, ?_⟩
  · intro ⟨b, i⟩
    cases b
    · exact hP₀.1 i
    · exact (Polynomial.natDegree_add_le (P₀ i) (P₁ i)).trans_lt
        (max_lt (hP₀.1 i) (hP₁.1 i))
  · intro ⟨b, i⟩ j hj
    cases b
    · exact hP₀.2 i j hj
    · have h0 := hP₀.2 i j hj
      have h1 := hP₁.2 i j hj
      simp only [Q, ↓reduceIte, eval_add]
      dsimp [U, V] at h0 h1
      rw [h0, h1]
      ring

/-- The concrete unique-decoding choice: at least `N-e` common agreeing
columns, with at most `N` exceptional values per scalar row. In particular,
rate-1/8 RS codes permit `e = floor(0.40N)` whenever their pinned radius
condition holds. -/
theorem far_pair_count_unique (T : Bool → ι → Fin N → F)
    (hfar : ¬ HasAgreement C (A := N - C.e)
      (fun bi : Bool × ι => T bi.1 bi.2)) :
    (univ.filter fun t : F =>
      HasAgreement C (A := N - C.e) (foldPair T t)).card ≤
      Fintype.card ι * N := by
  have hA : N ≤ (N - C.e) + C.e := by have := C.radius; omega
  exact far_pair_count C (A := N - C.e) (B := N)
    (RSCode.lineCertificate_uniqueDecoding C hA) T hfar

end GordieHowe.Folding.FoldedCodeLine
