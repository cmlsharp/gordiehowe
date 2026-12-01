-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Batch
public import Polygero.Algebra.PolynomialChallenges.CutoffChallenges

@[expose] public section

/-!
# The bridge to the vendored Polygero library

This is the only place where our objects are identified with the vendored library's: our
coefficient vectors with its polynomial challenges (`coeffEquiv`), our code with its Reed–Solomon
code of dimension `k + s` (`toCode`), our batched word, consistency, shift codimension and
rank-bad challenges with its response, consistency, consistency codimension and bad challenges,
and our column sets with its reindexing of a column set (`card_filter_comp_column`). No statement
outside this file mentions a vendored name; proofs elsewhere use these lemmas.
-/

namespace GordieHowe.PolyTest.Bridge

open Polynomial
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)
open RecursivePolygero.Local

variable {F : Type} [Field F] {N M : ℕ}


/-- The coefficient vector of a polynomial of degree `< n` gives it back
(`Polynomial.degreeLTEquiv`). -/
theorem degreeLTEquiv_symm_val {n : ℕ} (b : Fin n → F) :
    (((Polynomial.degreeLTEquiv F n).symm b : Polynomial.degreeLT F n) : F[X]) = ofCoeffs b := by
  have hm : ofCoeffs b ∈ Polynomial.degreeLT F n :=
    Polynomial.mem_degreeLT.mpr (RSCode.BerlekampWelch.degree_ofCoeffs_lt b)
  have : (Polynomial.degreeLTEquiv F n).symm b = ⟨ofCoeffs b, hm⟩ := by
    apply (Polynomial.degreeLTEquiv F n).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact (RSCode.BerlekampWelch.coeff_ofCoeffs b i).symm
  rw [this]

/-- **Coefficient vectors as vendored polynomial challenges.** -/
noncomputable def coeffEquiv (M s : ℕ) : (Fin M → Fin (s + 1) → F) ≃ₗ[F] Challenge F M s :=
  LinearEquiv.piCongrRight fun _ => (Polynomial.degreeLTEquiv F (s + 1)).symm

/-- A converted challenge evaluates as its coefficient vectors. -/
theorem coeffEquiv_eval {s : ℕ} (B : Fin M → Fin (s + 1) → F) (i : Fin M) (x : F) :
    ((coeffEquiv M s B i : Polynomial.degreeLT F (s + 1)) : F[X]).eval x = evalCoeffs (B i) x := by
  change (((Polynomial.degreeLTEquiv F (s + 1)).symm (B i) : Polynomial.degreeLT F (s + 1)) :
    F[X]).eval x = _
  rw [degreeLTEquiv_symm_val, RSCode.BerlekampWelch.eval_ofCoeffs]

/-- **The code as a vendored Reed–Solomon code of dimension `k + s`.** -/
def toCode (C : RSCode F N) (s : ℕ) (h : C.k + s ≤ N) : Codes.RSCode F N (C.k + s) :=
  ⟨C.D, C.D_injective, h⟩

/-- The vendored response of a converted challenge, plus a mask, is the batched word. -/
theorem response_coeffEquiv (C : RSCode F N) (s : ℕ) (h : C.k + s ≤ N) (W : RSCode.Matrix F M N)
    (g : Fin N → F) (B : Fin M → Fin (s + 1) → F) (j : Fin N) :
    response (toCode C s h) W (coeffEquiv M s B) j + g j = batched C W g B j := by
  simp only [response, batched, toCode, coeffEquiv_eval]
  exact add_comm _ _

/-- Membership in the vendored consistent challenges is membership in `consistentSpace`. -/
theorem coeffEquiv_mem_consistentChallenges (C : RSCode F N) (s : ℕ) (h : C.k + s ≤ N)
    (W : RSCode.Matrix F M N) (T : Finset (Fin N)) (B : Fin M → Fin (s + 1) → F) :
    coeffEquiv M s B ∈ consistentChallenges (toCode C s h) W T ↔ B ∈ consistentSpace C s W T := by
  have hr : ∀ j, response (toCode C s h) W (coeffEquiv M s B) j = batched C W 0 B j := fun j => by
    rw [← response_coeffEquiv C s h W 0 B j, Pi.zero_apply, add_zero]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, Polynomial.mem_degreeLT.mp p.2, fun j hj => (hr j).symm.trans (hp j hj)⟩
  · rintro ⟨p, hp, hpj⟩
    exact ⟨⟨p, Polynomial.mem_degreeLT.mpr hp⟩, fun j hj => (hr j).trans (hpj j hj)⟩

/-- **The shift codimension is the vendored consistency codimension.** -/
theorem shiftCodim_eq (C : RSCode F N) (s : ℕ) (h : C.k + s ≤ N) (W : RSCode.Matrix F M N)
    (T : Finset (Fin N)) :
    shiftCodim C s W T = fixedConsistencyCodimension (toCode C s h) W T s := by
  have hmap : (consistentSpace C s W T).map (coeffEquiv M s).toLinearMap =
      consistentChallenges (toCode C s h) W T := by
    ext B'
    obtain ⟨B, rfl⟩ := (coeffEquiv M s).surjective B'
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      coeffEquiv_mem_consistentChallenges]
  unfold shiftCodim fixedConsistencyCodimension fixedConsistencyDimension
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Consistency is the vendored joint consistency. -/
theorem consistent_iff_exists_joint (C : RSCode F N) (s : ℕ) (h : C.k + s ≤ N)
    (W : RSCode.Matrix F M N) (g : Fin N → F) (T : Finset (Fin N)) (B : Fin M → Fin (s + 1) → F) :
    Consistent C s W g T B ↔ ∃ p : DegreeLT F (C.k + s), ∀ j ∈ T,
      (p : F[X]).eval ((toCode C s h).node j) =
        response (toCode C s h) W (coeffEquiv M s B) j + g j := by
  simp only [response_coeffEquiv]
  constructor
  · rintro ⟨p, hp, hpj⟩
    exact ⟨⟨p, Polynomial.mem_degreeLT.mpr hp⟩, fun j hj => (hpj j hj).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Polynomial.mem_degreeLT.mp p.2, fun j hj => (hp j hj).symm⟩

/-- Rank-bad challenges are the vendored bad challenges. -/
theorem coeffEquiv_mem_badChallenges [Fintype F] [DecidableEq F] (C : RSCode F N) (s : ℕ)
    (h : C.k + s ≤ N) (W : RSCode.Matrix F M N) (g : Fin N → F) (B : Fin M → Fin (s + 1) → F) :
    coeffEquiv M s B ∈ ReducedSystems.badChallenges (toCode C s h) W g ↔ RankBad C s W g B := by
  classical
  unfold ReducedSystems.badChallenges RankBad
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · rintro ⟨T, ⟨hT, hc⟩, hB⟩
    refine ⟨T, by omega, by rwa [shiftCodim_eq C s h], ?_⟩
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hB).2
    exact (consistent_iff_exists_joint C s h W g T B).mpr ⟨p, hp⟩
  · rintro ⟨T, hT, hc, hB⟩
    refine ⟨T, ⟨by omega, by rwa [← shiftCodim_eq C s h]⟩, ?_⟩
    obtain ⟨p, hp⟩ := (consistent_iff_exists_joint C s h W g T B).mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩


/-- Counting the columns of `U` through the vendored reindexing of `U`. -/
theorem card_filter_comp_column (U : Finset (Fin N)) (P : Fin N → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i => P (RecursivePolygero.Local.Shift.column U i)).card =
      (U.filter P).card := by
  rw [← Finset.card_map ⟨_, RecursivePolygero.Local.Shift.column_injective U⟩]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨RecursivePolygero.Local.Shift.column_mem U i, hi⟩
  · rintro ⟨hj, hP⟩
    exact ⟨U.equivFin ⟨j, hj⟩, by simpa [RecursivePolygero.Local.Shift.column] using hP,
      by simp [RecursivePolygero.Local.Shift.column]⟩

end GordieHowe.PolyTest.Bridge
