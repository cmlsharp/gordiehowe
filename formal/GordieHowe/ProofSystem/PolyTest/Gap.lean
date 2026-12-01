-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.RankBad
public import Polygero.Algebra.ProximityGap
public import Polygero.Algebra.PolynomialChallenges.CanonicalCore

@[expose] public section

/-!
# The proximity gap at low shift codimension, and the normal of the far combinations

On a column set `U` of at least `k + 2s + 1` columns where rows `W` have shift codimension at
most `s` (`PolyTest.shiftCodim`), there is one set `E ⊆ U` of at most `s` columns, fixed by the
rows and `U`, such that every linear combination of the rows that agrees with a polynomial of
degree `< k + s` on `k + 2s` columns of `U` agrees with it on all of `U \ E`
(`exists_exceptional`).

When the rows are not, up to a common set of at most `s` columns, polynomials of degree `< k` on
`U` (`NearCode`), the coefficient vectors whose combination agrees with such a polynomial on
`k + 2s` columns of `U` lie in one hyperplane, fixed by the rows and `U`: they are orthogonal to
one nonzero vector (`IsNormal`, `exists_normal_of_not_nearCode`). A proper affine subspace of the
challenges has at most a `1 / |F|` fraction of them (`card_filter_affine_mul_le`).
-/

namespace GordieHowe.PolyTest

open Polynomial

variable {F : Type} [Field F] {N M : ℕ}

/-- **The word `w` is a polynomial of degree `< k` on `T`.** -/
def OnCode (C : RSCode F N) (T : Finset (Fin N)) (w : Fin N → F) : Prop :=
  ∃ p : F[X], p.degree < C.k ∧ ∀ j ∈ T, w j = p.eval (C.D j)

/-- **The rows are polynomials of degree `< k` on `T` up to `s` common columns**: one set `E` of at
most `s` columns of `T` outside which every row is a polynomial of degree `< k`. -/
def NearCode (C : RSCode F N) (s : ℕ) (T : Finset (Fin N)) (W : RSCode.Matrix F M N) : Prop :=
  ∃ E ⊆ T, E.card ≤ s ∧ ∀ i, OnCode C (T \ E) (W i)

open RecursivePolygero.Local RecursivePolygero.ProximityGap Bridge in
/-- **The proximity gap at low shift codimension**: on `U` with at least `k + 2s + 1` columns and
shift codimension at most `s`, one set `E ⊆ U` of at most `s` columns such that a linear
combination of the rows agreeing with a polynomial of degree `< k + s` on at least `k + 2s`
columns of `U` agrees with it on `U \ E`. -/
theorem exists_exceptional [DecidableEq F] (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    {U : Finset (Fin N)} (hU : C.k + 2 * s + 1 ≤ U.card) (hcod : shiftCodim C s W U ≤ s) :
    ∃ E ⊆ U, E.card ≤ s ∧ ∀ (c : Fin M → F) (p : F[X]), p.degree < (C.k + s : ℕ) →
      C.k + 2 * s ≤ (U.filter fun j => ∑ i, c i * W i j = p.eval (C.D j)).card →
        ∀ j ∈ U \ E, ∑ i, c i * W i j = p.eval (C.D j) := by
  have hN : C.k + s ≤ N := by
    have := U.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hδ : fixedConsistencyCodimension (toCode C s hN) W U s ≤ s := by
    rw [← shiftCodim_eq C s hN]
    exact hcod
  have hr := PolynomialClosure.joint_rank (toCode C s hN) W U (by omega)
  rw [ConsistencyClosure.rank_eq_restriction, PolynomialClosure.jointMap_range,
    polynomialSpace_restrict] at hr
  have hx : Function.Injective ((toCode C s hN).node ∘ Shift.column U) :=
    C.D_injective.comp (Shift.column_injective U)
  obtain ⟨E', hE', hgap⟩ := dimension_proximity_gap _ hx _ C.k s _ C.k_pos hδ
    (by omega) hr
  refine ⟨E'.map ⟨Shift.column U, Shift.column_injective U⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    exact Shift.column_mem U i
  · rw [Finset.card_map]
    omega
  · intro c p hp hcnt j hj
    let B : Fin M → Polynomial.degreeLT F (s + 1) := fun i =>
      ⟨Polynomial.C (c i), Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos s))⟩
    have h2 := (hgap 0 (Submodule.zero_mem _) B ⟨p, Polynomial.mem_degreeLT.mpr hp⟩).2
    have hb : ∀ i, (0 + batch ((toCode C s hN).node ∘ Shift.column U)
        (fun i => Shift.restrict U (W i)) B) i = ∑ l, c l * W l (Shift.column U i) := by
      intro i
      simp [batch, B, Shift.restrict]
    simp only [hb] at h2
    obtain ⟨hjU, hjE⟩ := Finset.mem_sdiff.mp hj
    have hi : Shift.column U (U.equivFin ⟨j, hjU⟩) = j := by simp [Shift.column]
    have hc : C.k + s + fixedConsistencyCodimension (toCode C s hN) W U s ≤
        (U.filter fun j => ∑ i, c i * W i j = p.eval (C.D j)).card := by omega
    have := h2 (hc.trans (card_filter_comp_column U _).symm.le)
      (U.equivFin ⟨j, hjU⟩) (fun hm => hjE (Finset.mem_map.mpr ⟨_, hm, hi⟩))
    simpa [hi, toCode] using this

/-- **A proper affine subspace has at most a `1 / |F|` fraction of the points**: the points `x`
with `L x + v ∈ P`, when some point is not of this kind. -/
theorem card_filter_affine_mul_le [Fintype F] {m : ℕ} {V : Type} [AddCommGroup V] [Module F V]
    (L : (Fin m → F) →ₗ[F] V) (v : V) (P : Submodule F V) [DecidablePred (· ∈ P)]
    (h : ∃ x, L x + v ∉ P) :
    (Finset.univ.filter fun x => L x + v ∈ P).card * Fintype.card F ≤ Fintype.card F ^ m := by
  classical
  by_cases hne : ∃ x₀, L x₀ + v ∈ P
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨x, hx⟩ := h
    have hK : P.comap L ≠ ⊤ := by
      intro hK
      have hm : L (x - x₀) ∈ P := Submodule.mem_comap.mp (hK ▸ Submodule.mem_top)
      apply hx
      convert P.add_mem hm hx₀ using 1
      rw [map_sub]
      abel
    have hcard : (Finset.univ.filter fun x => L x + v ∈ P).card ≤
        (Finset.univ.filter fun y => y ∈ P.comap L).card :=
      Finset.card_le_card_of_injOn (fun y => y - x₀)
        (fun y hy => by
          have hy' := (Finset.mem_filter.mp hy).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.mem_comap.mpr ?_⟩
          convert P.sub_mem hy' hx₀ using 1
          rw [map_sub]
          abel)
        (fun a _ b _ hab => sub_left_injective hab)
    have hK2 : (Finset.univ.filter fun y => y ∈ P.comap L).card =
        Fintype.card F ^ Module.finrank F (P.comap L) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := P.comap L), Nat.card_eq_fintype_card]
    rw [hK2] at hcard
    have hlt := Submodule.finrank_lt hK
    rw [Module.finrank_fin_fun] at hlt
    calc _ ≤ Fintype.card F ^ Module.finrank F (P.comap L) * Fintype.card F :=
          Nat.mul_le_mul_right _ hcard
      _ = Fintype.card F ^ (Module.finrank F (P.comap L) + 1) := (pow_succ _ _).symm
      _ ≤ Fintype.card F ^ m := Nat.pow_le_pow_right Fintype.card_pos hlt
  · push Not at hne
    rw [Finset.filter_false_of_mem fun x _ => hne x]
    simp

/-- **An affine hyperplane has a `1 / |F|` fraction of the points**: the `α` with
`Σ_l α_l ρ_l = b`, for `ρ ≠ 0`. -/
theorem card_filter_dot_eq_mul_le [Fintype F] [DecidableEq F] {m : ℕ} {ρ : Fin m → F}
    (hρ : ρ ≠ 0) (b : F) :
    (Finset.univ.filter fun α : Fin m → F => ∑ l, α l * ρ l = b).card * Fintype.card F ≤
      Fintype.card F ^ m := by
  classical
  let L : (Fin m → F) →ₗ[F] F :=
    { toFun := fun α => ∑ l, α l * ρ l
      map_add' := fun _ _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hρ
  have h : ∃ α, L α + -b ∉ (⊥ : Submodule F F) := by
    by_cases hb : b = 0
    · refine ⟨Pi.single l₀ 1, ?_⟩
      simpa [L, hb, Pi.single_apply] using hl₀
    · exact ⟨0, by simp [L, hb]⟩
  have := card_filter_affine_mul_le L (-b) ⊥ h
  convert this using 3
  ext α
  simp [L, add_neg_eq_zero]

/-- **The words that are polynomials of degree `< k` on `T`**, a subspace. -/
def onCodeSpace (C : RSCode F N) (T : Finset (Fin N)) : Submodule F (Fin N → F) where
  carrier := {w | OnCode C T w}
  zero_mem' := ⟨0, by simp, fun j _ => by simp⟩
  add_mem' := by
    rintro a b ⟨p, hp, hpj⟩ ⟨q, hq, hqj⟩
    exact ⟨p + q, (Polynomial.degree_add_le _ _).trans_lt (max_lt hp hq),
      fun j hj => by simp [hpj j hj, hqj j hj]⟩
  smul_mem' := by
    rintro c a ⟨p, hp, hpj⟩
    exact ⟨c • p, (Polynomial.degree_smul_le _ _).trans_lt hp, fun j hj => by simp [hpj j hj]⟩

/-- Membership in `onCodeSpace` is `OnCode`. -/
@[simp] theorem mem_onCodeSpace {C : RSCode F N} {T : Finset (Fin N)} {w : Fin N → F} :
    w ∈ onCodeSpace C T ↔ OnCode C T w :=
  Iff.rfl

/-- **A normal of the far combinations**: a nonzero coefficient vector `u` orthogonal to every
coefficient vector `a` whose combination `Σ_i a_i W_i` agrees with a polynomial of degree `< k` on
at least `k + 2s` columns of `U`. -/
def IsNormal (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N) (U : Finset (Fin N))
    (u : Fin M → F) : Prop :=
  u ≠ 0 ∧ ∀ a : Fin M → F,
    (∃ G ⊆ U, C.k + 2 * s ≤ G.card ∧ OnCode C G fun j => ∑ i, a i * W i j) →
      ∑ i, u i * a i = 0

/-- **The far combinations lie in one hyperplane**: on `U` with at least `k + 2s + 1` columns and
shift codimension at most `s`, rows that are not polynomials of degree `< k` on `U` up to `s`
common columns have a normal of their combinations agreeing with such a polynomial on `k + 2s`
columns of `U` (`IsNormal`), fixed by the rows and `U`. -/
theorem exists_normal_of_not_nearCode [DecidableEq F] (C : RSCode F N) (s : ℕ)
    (W : RSCode.Matrix F M N) {U : Finset (Fin N)} (hU : C.k + 2 * s + 1 ≤ U.card)
    (hcod : shiftCodim C s W U ≤ s) (hfar : ¬ NearCode C s U W) :
    ∃ u, IsNormal C s W U u := by
  classical
  obtain ⟨E, hEU, hE, hgap⟩ := exists_exceptional C s W hU hcod
  let L : (Fin M → F) →ₗ[F] (Fin N → F) :=
    { toFun := fun a j => ∑ i, a i * W i j
      map_add' := fun _ _ => by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext j; simp [Finset.mul_sum, mul_assoc] }
  have hL : ∀ a j, L a j = ∑ i, a i * W i j := fun _ _ => rfl
  have hS : (onCodeSpace C (U \ E)).comap L < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hfar ⟨E, hEU, hE, fun i => ?_⟩
    have hm : (Pi.single i 1 : Fin M → F) ∈ (onCodeSpace C (U \ E)).comap L :=
      htop ▸ Submodule.mem_top
    have h1 := mem_onCodeSpace.mp (Submodule.mem_comap.mp hm)
    convert h1 using 1
    funext j
    rw [hL]
    simp [Pi.single_apply]
  obtain ⟨f, hf0, hfS⟩ := Submodule.exists_le_ker_of_lt_top _ hS
  have hsum : ∀ a : Fin M → F, f a = ∑ i, a i * f (Pi.single i 1) := fun a => by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (a i) : Fin M → F) = a i • Pi.single i 1 by
      funext j; simp [Pi.single_apply], map_smul, smul_eq_mul]
  refine ⟨fun i => f (Pi.single i 1), fun h0 => hf0 (LinearMap.ext fun a => ?_), ?_⟩
  · rw [hsum a, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [show f (Pi.single i 1) = 0 from congrFun h0 i,
      mul_zero]
  · rintro a ⟨G, hGU, hG, p, hp, hpG⟩
    have hcnt : C.k + 2 * s ≤ (U.filter fun j => ∑ i, a i * W i j = p.eval (C.D j)).card :=
      hG.trans (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨hGU hj, hpG j hj⟩)
    have ha : a ∈ (onCodeSpace C (U \ E)).comap L :=
      Submodule.mem_comap.mpr (mem_onCodeSpace.mpr ⟨p, hp, fun j hj => by
        rw [hL]
        exact hgap a p (hp.trans_le (by exact_mod_cast Nat.le_add_right _ _)) hcnt j hj⟩)
    have h2 := LinearMap.mem_ker.mp (hfS ha)
    rw [hsum] at h2
    simpa [mul_comm] using h2

end GordieHowe.PolyTest
