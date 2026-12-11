-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Batch
public import GordieHowe.Foundations.ReedSolomon.ErrorLocator
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-!
# The common error locator at low shift codimension

On a column set `U` where rows `W` have shift codimension `δ ≤ s` (`PolyTest.shiftCodim`) and
`|U| > k + s + δ`, one monic polynomial `χ` of degree at most `δ` and polynomials `P_i` of degree
`< k + s` have `χ(x_j) · W i j = P_i(x_j)` for every row `i` and every column `j ∈ U`
(`exists_locator`). On at least `k + 2s + 1` columns this holds with `deg χ ≤ s`
(`exists_locator_of_card`). The rows are then, on `U`, rational functions with the common
denominator `χ`; the columns of `U` where they can fail to be polynomials are the roots of `χ` in
`U`, at most `deg χ` of them (`card_filter_eval_eq_zero_le`).

A linear combination of the rows agreeing on `k + 2s` columns of `U` with a polynomial `p` of
degree `< k + s` agrees with it on `U` off the roots of `χ`: `χ · p` and `Σ_i c_i P_i` have degree
`< k + 2s` and agree there (`exists_exceptional_of_locator`).

The proof is by duality. With the weighted pairing on `U` (`ErrorLocator.pairing`), the
polynomials `f` of degree `< |U| - k - s` orthogonal to every shift `X ^ e · W_i`, `e ≤ s`, form a
space `S` of codimension at most `δ` (`finrank_annihilator_add_shiftCodim`). Every `X ^ e · f`
with `f ∈ S` is orthogonal to all rows, and the growth of `S, S + X·S, …` gives one monic `χ`
of degree at most `δ` with `χ · g` orthogonal to all rows for every `g` of degree
`< |U| - k - s` (`ErrorLocator.exists_monic_mul_mem`). Orthogonality makes each `χ · W_i` a
polynomial of degree `< k + s` on `U`.
-/

namespace GordieHowe.PolyTest

open Polynomial Module
open GordieHowe.ErrorLocator

variable {F : Type} [Field F] {N M : ℕ}

/-- The pairing of a batched word, as a sum over the rows and shifts. -/
theorem pairing_batched (C : RSCode F N) {s : ℕ} (W : RSCode.Matrix F M N) (U : Finset (Fin N))
    (B : Fin M → Fin (s + 1) → F) (f : F[X]) :
    pairing U C.D (batched C W 0 B) f =
      ∑ i, ∑ e : Fin (s + 1), B i e * pairing U C.D (W i) (X ^ (e : ℕ) * f) := by
  simp only [pairing_apply, batched, RSCode.BerlekampWelch.evalCoeffs, Pi.zero_apply, zero_add,
    eval_mul, eval_pow, eval_X, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The pairing of the challenges with low-degree polynomials**: `B` and `f` (of degree
`< |U| - k - s`) pair to `Σ_i Σ_e B i e ⟨W_i, X ^ e · f⟩`. -/
noncomputable def challengePairing (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (U : Finset (Fin N)) (r : ℕ) :
    (Fin M → Fin (s + 1) → F) →ₗ[F] Module.Dual F (degreeLT F r) :=
  LinearMap.mk₂ F
    (fun B f => ∑ i, ∑ e : Fin (s + 1), B i e * pairing U C.D (W i) (X ^ (e : ℕ) * (f : F[X])))
    (fun B B' f => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c B f => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun B f f' => by
      simp only [Submodule.coe_add, mul_add, map_add, Finset.sum_add_distrib])
    (fun c B f => by
      simp only [Submodule.coe_smul, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem challengePairing_apply (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (U : Finset (Fin N)) (r : ℕ) (B : Fin M → Fin (s + 1) → F) (f : degreeLT F r) :
    challengePairing C s W U r B f =
      ∑ i, ∑ e : Fin (s + 1), B i e * pairing U C.D (W i) (X ^ (e : ℕ) * (f : F[X])) := by
  rw [challengePairing, LinearMap.mk₂_apply]

/-- **The orthogonal space**: the polynomials of degree `< r` orthogonal to every shift
`X ^ e · W_i`, `e ≤ s`. -/
noncomputable def shiftAnnihilator (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (U : Finset (Fin N)) (r : ℕ) : Submodule F F[X] :=
  (LinearMap.range (challengePairing C s W U r)).dualCoannihilator.map (degreeLT F r).subtype

theorem shiftAnnihilator_le (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (U : Finset (Fin N)) (r : ℕ) : shiftAnnihilator C s W U r ≤ degreeLT F r :=
  Submodule.map_subtype_le _ _

theorem pairing_eq_zero_of_mem_shiftAnnihilator {C : RSCode F N} {s : ℕ}
    {W : RSCode.Matrix F M N} {U : Finset (Fin N)} {r : ℕ} {f : F[X]}
    (hf : f ∈ shiftAnnihilator C s W U r) (i : Fin M) (e : Fin (s + 1)) :
    pairing U C.D (W i) (X ^ (e : ℕ) * f) = 0 := by
  classical
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
  have h := (Submodule.mem_dualCoannihilator g).mp hg _
    (LinearMap.mem_range_self _ (Pi.single i (Pi.single e 1)))
  rw [challengePairing_apply, Finset.sum_eq_single i
      (fun i' _ hi' => Finset.sum_eq_zero fun e' _ => by
        rw [Pi.single_eq_of_ne hi', Pi.zero_apply, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single e
      (fun e' _ he' => by rw [Pi.single_eq_same, Pi.single_eq_of_ne he', zero_mul])
      (fun he => absurd (Finset.mem_univ e) he),
    Pi.single_eq_same, Pi.single_eq_same, one_mul] at h
  exact h

/-- **The orthogonal space has codimension at most the shift codimension**, on `U` with at least
`k + s` columns and `r = |U| - k - s`. -/
theorem finrank_annihilator_add_shiftCodim (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (U : Finset (Fin N)) :
    U.card - (C.k + s) ≤
      finrank F (shiftAnnihilator C s W U (U.card - (C.k + s))) + shiftCodim C s W U := by
  set r := U.card - (C.k + s) with hr
  set Ψ := challengePairing C s W U r
  have hinj : Set.InjOn C.D U := fun a _ b _ h => C.D_injective h
  -- The consistent challenges pair to zero with every polynomial of degree `< r`.
  have hker : consistentSpace C s W U ≤ LinearMap.ker Ψ := by
    rintro B ⟨p, hp, hpj⟩
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun f => ?_)
    rw [challengePairing_apply, ← pairing_batched, LinearMap.zero_apply]
    exact pairing_eq_zero_of_eq_eval hinj hp (fun j hj => hpj j hj) (mem_degreeLT.mp f.2)
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range Ψ)
  have h3 := Submodule.finrank_mono hker
  have hS : finrank F (shiftAnnihilator C s W U r) =
      finrank F (LinearMap.range Ψ).dualCoannihilator :=
    (Submodule.equivMapOfInjective _ (degreeLT F r).injective_subtype _).finrank_eq.symm
  have hch : finrank F (Fin M → Fin (s + 1) → F) = M * (s + 1) := by
    simp [Module.finrank_pi_fintype]
  rw [finrank_degreeLT] at h2
  rw [shiftCodim.eq_1]
  omega

/-- **The common error locator**: on `U` with more than `k + s + δ` columns, where `δ ≤ s` is the
shift codimension of the rows, one monic `χ` of degree at most `δ` and polynomials `P_i` of
degree `< k + s` have `χ(x_j) · W i j = P_i(x_j)` for every row `i` and column `j ∈ U`. -/
theorem exists_locator (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N) {U : Finset (Fin N)}
    (hU : C.k + s + shiftCodim C s W U < U.card) (hcod : shiftCodim C s W U ≤ s) :
    ∃ χ : F[X], χ.Monic ∧ χ.natDegree ≤ shiftCodim C s W U ∧ ∃ P : Fin M → F[X],
      (∀ i, (P i).degree < (C.k + s : ℕ)) ∧
        ∀ i, ∀ j ∈ U, χ.eval (C.D j) * W i j = (P i).eval (C.D j) := by
  set r := U.card - (C.k + s) with hr
  have hinj : Set.InjOn C.D U := fun a _ b _ h => C.D_injective h
  let T : Submodule F F[X] := ⨅ i, LinearMap.ker (pairing U C.D (W i))
  have hST : ∀ f ∈ shiftAnnihilator C s W U r, ∀ e ≤ s, X ^ e * f ∈ T := fun f hf e he =>
    Submodule.mem_iInf _ |>.mpr fun i => LinearMap.mem_ker.mpr
      (pairing_eq_zero_of_mem_shiftAnnihilator hf i ⟨e, by omega⟩)
  obtain ⟨χ, hχ, hdeg, hχT⟩ := exists_monic_mul_mem (shiftAnnihilator_le C s W U r)
    (finrank_annihilator_add_shiftCodim C s W U) hcod (by omega) hST
  have hP : ∀ i, ∃ P : F[X], P.degree < (C.k + s : ℕ) ∧
      ∀ j ∈ U, χ.eval (C.D j) * W i j = P.eval (C.D j) := fun i =>
    exists_eq_eval_of_pairing_eq_zero hinj fun f hf => by
      have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (hχT f (mem_degreeLT.mpr hf)) i)
      rw [pairing_apply] at h ⊢
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [eval_mul]; ring
  choose P hPdeg hPeq using hP
  exact ⟨χ, hχ, hdeg, P, hPdeg, hPeq⟩

/-- **The common error locator on `k + 2s + 1` columns**: `deg χ ≤ s`. -/
theorem exists_locator_of_card (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    {U : Finset (Fin N)} (hU : C.k + 2 * s + 1 ≤ U.card) (hcod : shiftCodim C s W U ≤ s) :
    ∃ χ : F[X], χ.Monic ∧ χ.natDegree ≤ s ∧ ∃ P : Fin M → F[X],
      (∀ i, (P i).degree < (C.k + s : ℕ)) ∧
        ∀ i, ∀ j ∈ U, χ.eval (C.D j) * W i j = (P i).eval (C.D j) := by
  obtain ⟨χ, hχ, hdeg, hP⟩ := exists_locator C s W (by omega) hcod
  exact ⟨χ, hχ, hdeg.trans hcod, hP⟩

/-- **A nonzero polynomial vanishes on at most its degree many columns.** -/
theorem card_filter_eval_eq_zero_le [DecidableEq F] (C : RSCode F N) (U : Finset (Fin N))
    {χ : F[X]} (hχ : χ ≠ 0) :
    (U.filter fun j => χ.eval (C.D j) = 0).card ≤ χ.natDegree := by
  rw [← Finset.card_image_of_injective _ C.D_injective]
  refine card_le_degree_of_subset_roots fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  exact (mem_roots hχ).mpr (Finset.mem_filter.mp hj).2

/-- **The proximity gap from a common error locator**: if `χ(x_j) · W i j = P_i(x_j)` on `U`,
with `χ` monic of degree at most `s` and `deg P_i < k + s`, then off the at most `s` roots of
`χ` in `U`, every linear combination of the rows agreeing with a polynomial of degree `< k + s`
on at least `k + 2s` columns of `U` agrees with it. -/
theorem exists_exceptional_of_locator [DecidableEq F] (C : RSCode F N) (s : ℕ)
    (W : RSCode.Matrix F M N) {U : Finset (Fin N)} {χ : F[X]} (hχ : χ.Monic)
    (hdeg : χ.natDegree ≤ s) {P : Fin M → F[X]} (hP : ∀ i, (P i).degree < (C.k + s : ℕ))
    (hW : ∀ i, ∀ j ∈ U, χ.eval (C.D j) * W i j = (P i).eval (C.D j)) :
    ∃ E ⊆ U, E.card ≤ s ∧ ∀ (c : Fin M → F) (p : F[X]), p.degree < (C.k + s : ℕ) →
      C.k + 2 * s ≤ (U.filter fun j => ∑ i, c i * W i j = p.eval (C.D j)).card →
        ∀ j ∈ U \ E, ∑ i, c i * W i j = p.eval (C.D j) := by
  refine ⟨U.filter fun j => χ.eval (C.D j) = 0, Finset.filter_subset _ _,
    (card_filter_eval_eq_zero_le C U hχ.ne_zero).trans hdeg, ?_⟩
  intro c p hp hcnt j hj
  obtain ⟨hjU, hjE⟩ := Finset.mem_sdiff.mp hj
  have hχj : χ.eval (C.D j) ≠ 0 := fun h0 => hjE (Finset.mem_filter.mpr ⟨hjU, h0⟩)
  set Q : F[X] := ∑ i, c i • P i with hQdef
  have hQ : ∀ j ∈ U, χ.eval (C.D j) * ∑ i, c i * W i j = Q.eval (C.D j) := fun j hj => by
    rw [hQdef, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul, ← hW i j hj, smul_eq_mul]
    ring
  have hQdeg : Q.degree < (C.k + s : ℕ) :=
    mem_degreeLT.mp (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (mem_degreeLT.mpr (hP i)))
  have hχp : (χ * p).degree < (C.k + 2 * s : ℕ) := by
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hχ.ne_zero hp0), natDegree_mul hχ.ne_zero hp0]
    have := (natDegree_lt_iff_degree_lt hp0).mpr hp
    omega
  have heq : χ * p = Q := by
    set A := U.filter fun j => ∑ i, c i * W i j = p.eval (C.D j)
    refine eq_of_degree_sub_lt_of_eval_finset_eq (A.image C.D) ?_ ?_
    · rw [Finset.card_image_of_injective _ C.D_injective]
      refine (degree_sub_le _ _).trans_lt (max_lt hχp ?_) |>.trans_le ?_
      · exact hQdeg.trans_le (by exact_mod_cast (by omega : C.k + s ≤ C.k + 2 * s))
      · exact_mod_cast hcnt
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hiU, hiA⟩ := Finset.mem_filter.mp hi
      rw [eval_mul, ← hiA, hQ i hiU]
  have h := hQ j hjU
  rw [← heq, eval_mul] at h
  exact mul_left_cancel₀ hχj h

end GordieHowe.PolyTest
