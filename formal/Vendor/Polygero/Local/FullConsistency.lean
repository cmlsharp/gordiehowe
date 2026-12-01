/-
Vendored from https://github.com/longfellow-zk/longfellow-zk, commit f3e77e22,
file formal/polygero/Local/FullConsistency.lean.
Copyright 2025 Google LLC
Licensed under the Apache License, Version 2.0 (Vendor/Polygero-LICENSE).
Modified for the GordieHowe module system and toolchain; cut to its first section (`Rows`); the
later sections, stated over the protocol records, and their two imports are omitted.
-/
module

public import Polygero.Algebra.PolynomialChallenges.RowConsistency
public import Polygero.Algebra.PolynomialChallenges.AffineInstance

@[expose] public section

/-! Fixed row polynomials under full consistency, and the identities certified
by their agreement with sufficiently many good columns. -/
namespace RecursivePolygero
open Polynomial Finset Codes Local
attribute [local instance] Classical.propDecidable
section Rows
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m k s : ℕ}

/-- Full affine consistency on any sufficiently large set supplies the mask
polynomial and the lower-degree row polynomials. -/
theorem affine_rows_of_full_consistency
    (C : RSCode F n (k+s)) (W : Fin m → Word F n) (mask : Word F n)
    (S : Finset (Fin n)) (hk : 1 ≤ k) (hsize : k+s < S.card)
    (hfull : Affine.consistent C W mask S = univ) :
    ∃ fstar : DegreeLT F (k+s), ∃ f : Fin m → DegreeLT F k,
      (∀ j ∈ S, (fstar : F[X]).eval (C.node j) = mask j) ∧
      (∀ i j, j ∈ S → W i j = (f i : F[X]).eval (C.node j)) := by
  have hz : (0 : Challenge F m s) ∈ Affine.consistent C W mask S := by rw [hfull]; simp
  obtain ⟨fstar,hstar⟩ := (mem_filter.mp hz).2
  have hlinear : consistentChallenges (s := s) C W S = ⊤ := by
    apply top_unique
    intro B _
    have hb : B ∈ Affine.consistent C W mask S := by rw [hfull]; simp
    simpa only [sub_zero] using (Affine.mem_consistent_iff_sub_mem C W mask S 0 hz B).mp hb
  obtain ⟨f,hf⟩ := rows_of_full_consistency C W S hk hsize hlinear
  refine ⟨fstar,f,?_,hf⟩
  intro j hj
  simpa [response] using hstar j hj

omit [Fintype F] [DecidableEq F] in
/-- Agreement on a sufficiently large set identifies the primary response. -/
theorem primary_eq_of_full_set_agreement
    (C : RSCode F n (k+s)) (W : Fin m → Word F n) (mask : Word F n)
    (S : Finset (Fin n)) (hk : 1 ≤ k) (hsize : k+s ≤ S.card)
    (fstar : DegreeLT F (k+s)) (f : Fin m → DegreeLT F k)
    (hstar : ∀ j ∈ S, (fstar : F[X]).eval (C.node j) = mask j)
    (hf : ∀ i j, j ∈ S → W i j = (f i : F[X]).eval (C.node j))
    (B : Challenge F m s) (p : DegreeLT F (k+s))
    (hp : ∀ j ∈ S, (p : F[X]).eval (C.node j) = response C W B j + mask j) :
    (p : F[X]) = fstar + ∑ i, (B i : F[X]) * (f i : F[X]) := by
  have hprod (i) : (B i : F[X]) * (f i : F[X]) ∈ degreeLT F (k+s) := by
    have h := mul_mem_degreeLT_add_sub_one (by omega : 1 ≤ s+1) hk (B i).2 (f i).2
    convert h using 1
    congr 1
    omega
  have hdeg : (fstar : F[X]) + ∑ i, (B i : F[X]) * (f i : F[X]) ∈ degreeLT F (k+s) :=
    (degreeLT F (k+s)).add_mem fstar.2 ((degreeLT F (k+s)).sum_mem (fun i _ => hprod i))
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S C.node_injective.injOn
  · exact (mem_degreeLT.mp p.2).trans_le (by exact_mod_cast hsize)
  · exact (mem_degreeLT.mp hdeg).trans_le (by exact_mod_cast hsize)
  · intro j hj
    rw [hp j hj]
    simp only [eval_add, eval_finsetSum, eval_mul, hstar j hj, response]
    simp_rw [hf _ j hj]
    exact add_comm _ _
end Rows

end RecursivePolygero
