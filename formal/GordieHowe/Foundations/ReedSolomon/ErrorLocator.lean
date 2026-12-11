-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

public section

/-!
# Common error locators: the polynomial lemmas

Two groups of lemmas behind the common error locator of polynomially batched Reed–Solomon rows
(`GordieHowe.PolyTest.exists_locator`).

**Shift growth of polynomial spaces.** A nonzero space `B` of polynomials of bounded degree whose
sum with `X · B` has dimension at most `dim B + 1` is `h · F[X]_{<dim B}` for one nonzero `h`
(`exists_eq_map_mulLeft_degreeLT`). Consequently, if every `X ^ e · f` with `f ∈ S`, `e ≤ s` lies
in a space `T`, where `S ⊆ F[X]_{<r}` has codimension `δ ≤ s` and `δ < r`, then one monic `χ` of
degree at most `δ` has `χ · F[X]_{<r} ⊆ T` (`exists_monic_mul_mem`).

**The weighted pairing on a point set.** On distinct points `x_j`, `j ∈ U`, with the Lagrange
weights `ω_j = ∏_{l ≠ j} (x_j - x_l)⁻¹` (`Lagrange.nodalWeight`), `Σ_j ω_j Q(x_j)` is the
coefficient of `X ^ (|U| - 1)` in `Q` when `deg Q < |U|` (`sum_nodalWeight_mul_eval`). The
pairing `⟨w, f⟩ = Σ_j ω_j w_j f(x_j)` (`pairing`) then characterizes the words that agree on `U`
with a polynomial of degree `< d`: exactly those orthogonal to every `f` of degree `< |U| - d`
(`pairing_eq_zero_of_eq_eval`, `exists_eq_eval_of_pairing_eq_zero`). This is the duality of
generalized Reed–Solomon codes (MacWilliams and Sloane, "The Theory of Error-Correcting Codes",
ch. 10, §8).
-/

namespace GordieHowe.ErrorLocator

open Polynomial Module

variable {F : Type*} [Field F]

/-! ### Shift growth of polynomial spaces -/

instance finiteDimensional_degreeLT (n : ℕ) : FiniteDimensional F (degreeLT F n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv F n).symm

theorem finrank_degreeLT (n : ℕ) : finrank F (degreeLT F n) = n := by
  rw [(degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun]

/-- Multiplication by a nonzero polynomial is injective. -/
theorem mulLeft_injective {p : F[X]} (hp : p ≠ 0) : Function.Injective (LinearMap.mulLeft F p) :=
  fun a b h => mul_left_cancel₀ hp (by simpa only [LinearMap.mulLeft_apply] using h)

theorem finrank_map_mulLeft {p : F[X]} (hp : p ≠ 0) (B : Submodule F F[X]) :
    finrank F (B.map (LinearMap.mulLeft F p)) = finrank F B :=
  (Submodule.equivMapOfInjective _ (mulLeft_injective hp) B).finrank_eq.symm

theorem X_mul_mem_degreeLT {z : F[X]} {n : ℕ} (hz : z ∈ degreeLT F n) :
    X * z ∈ degreeLT F (n + 1) := by
  rw [mem_degreeLT] at hz ⊢
  by_cases h0 : z = 0
  · rw [h0, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  have hz' : z.natDegree < n := (natDegree_lt_iff_degree_lt h0).mpr hz
  have hlt : (X * z).natDegree < n + 1 := by
    rw [natDegree_X_mul h0]
    omega
  exact (natDegree_lt_iff_degree_lt (mul_ne_zero X_ne_zero h0)).mp hlt

theorem divX_mem_degreeLT {g : F[X]} {n : ℕ} (hg : g ∈ degreeLT F (n + 1)) :
    divX g ∈ degreeLT F n := by
  rw [mem_degreeLT] at hg ⊢
  by_cases h0 : divX g = 0
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [h, divX_zero])
  have hg' : g.natDegree < n + 1 := (natDegree_lt_iff_degree_lt hg0).mpr hg
  have hlt : (divX g).natDegree < n := by
    have := natDegree_lt_natDegree h0 (degree_divX_lt hg0)
    omega
  exact (natDegree_lt_iff_degree_lt h0).mp hlt

theorem C_mem_degreeLT {n : ℕ} (hn : 0 < n) (c : F) : Polynomial.C c ∈ degreeLT F n :=
  mem_degreeLT.mpr (degree_C_le.trans_lt (by exact_mod_cast hn))

/-- A nonzero space of polynomials of bounded degree is not closed under multiplication by `X`. -/
theorem not_map_mulLeft_X_le {B : Submodule F F[X]} {d : ℕ} (hB : B ≤ degreeLT F d)
    (hB0 : B ≠ ⊥) : ¬ B.map (LinearMap.mulLeft F X) ≤ B := by
  intro hle
  obtain ⟨f, hfB, hf0⟩ := (Submodule.ne_bot_iff B).mp hB0
  have hpow : ∀ m : ℕ, X ^ m * f ∈ B := by
    intro m
    induction m with
    | zero => simpa using hfB
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact hle (Submodule.mem_map.mpr ⟨_, ih, by rw [LinearMap.mulLeft_apply]⟩)
  have hdeg := mem_degreeLT.mp (hB (hpow d))
  have hc := coeff_eq_zero_of_degree_lt (n := f.natDegree + d)
    (hdeg.trans_le (by exact_mod_cast Nat.le_add_left d f.natDegree))
  rw [coeff_X_pow_mul] at hc
  exact hf0 (leadingCoeff_eq_zero.mp hc)

/-- **Slow shift growth gives a multiple of `F[X]_{<b}`**: a nonzero space `B` of polynomials of
degree `< d` with `dim (B + X · B) ≤ dim B + 1` is `h · F[X]_{<dim B}` for a nonzero `h`. -/
theorem exists_eq_map_mulLeft_degreeLT {d : ℕ} (B : Submodule F F[X]) (hB : B ≤ degreeLT F d)
    (hB0 : B ≠ ⊥)
    (hg : finrank F ↥(B ⊔ B.map (LinearMap.mulLeft F X)) ≤ finrank F B + 1) :
    ∃ h : F[X], h ≠ 0 ∧ B = (degreeLT F (finrank F B)).map (LinearMap.mulLeft F h) := by
  obtain ⟨b, hb⟩ : ∃ b, finrank F B = b := ⟨_, rfl⟩
  induction b using Nat.strong_induction_on generalizing B with
  | _ b ih =>
  have : FiniteDimensional F B := Submodule.finiteDimensional_of_le hB
  have hX : (X : F[X]) ≠ 0 := X_ne_zero
  obtain ⟨f, hfB, hf0⟩ := (Submodule.ne_bot_iff B).mp hB0
  have hbpos : 0 < b := by
    rw [← hb]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f, hfB⟩, fun h => hf0 (congrArg Subtype.val h)⟩
  -- `D`: the elements of `B` whose multiple by `X` stays in `B`.
  set D := B ⊓ B.comap (LinearMap.mulLeft F X) with hD
  have hDB : D ≤ B := inf_le_left
  have : FiniteDimensional F D := Submodule.finiteDimensional_of_le hDB
  have hDX : ∀ z ∈ D, X * z ∈ B := fun z hz => by
    simpa only [LinearMap.mulLeft_apply] using
      Submodule.mem_comap.mp (Submodule.mem_inf.mp hz).2
  have hinf : B ⊓ B.map (LinearMap.mulLeft F X) ≤ D.map (LinearMap.mulLeft F X) := by
    rintro y ⟨hyB, hyM⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hyM
    exact Submodule.mem_map.mpr ⟨z, Submodule.mem_inf.mpr ⟨hz, Submodule.mem_comap.mpr hyB⟩, rfl⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B (B.map (LinearMap.mulLeft F X))
  have hMr := finrank_map_mulLeft hX B
  have h1 : finrank F ↥(B ⊓ B.map (LinearMap.mulLeft F X)) ≤ finrank F D := by
    rw [← finrank_map_mulLeft hX D]
    exact Submodule.finrank_mono hinf
  have hDlt : D < B := lt_of_le_of_ne hDB fun hDeq => not_map_mulLeft_X_le hB hB0 (by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [LinearMap.mulLeft_apply]
    exact hDX z (hDeq ▸ hz))
  have h2 := Submodule.finrank_lt_finrank_of_lt hDlt
  have hDb : finrank F D = b - 1 := by omega
  -- Some nonzero `h` with `h · F[X]_{<b} ⊆ B`.
  obtain ⟨h, hh0, hle⟩ : ∃ h : F[X], h ≠ 0 ∧
      (degreeLT F b).map (LinearMap.mulLeft F h) ≤ B := by
    rcases Nat.lt_or_ge b 2 with hb1 | hb2
    · refine ⟨f, hf0, fun y hy => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
      have hp1 : p ∈ degreeLT F (0 + 1) := by
        rw [show (0 + 1 : ℕ) = b by omega]
        exact hp
      rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hp1
      rw [LinearMap.mulLeft_apply, eq_C_of_degree_le_zero (p := p) (by simpa using hp1), mul_comm,
        ← smul_eq_C_mul]
      exact B.smul_mem _ hfB
    · have hD0 : D ≠ ⊥ := fun h0 => by
        rw [h0, finrank_bot] at hDb
        omega
      have hgD : finrank F ↥(D ⊔ D.map (LinearMap.mulLeft F X)) ≤ finrank F D + 1 := by
        have hle : D ⊔ D.map (LinearMap.mulLeft F X) ≤ B := sup_le hDB fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
          rw [LinearMap.mulLeft_apply]
          exact hDX z hz
        have := Submodule.finrank_mono hle
        omega
      obtain ⟨h, hh0, hDeq⟩ := ih (b - 1) (by omega) D (hDB.trans hB) hD0 hgD hDb
      refine ⟨h, hh0, fun y hy => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
      have hmemD : ∀ q ∈ degreeLT F (b - 1), h * q ∈ D := fun q hq => by
        rw [hDeq, hDb]
        exact Submodule.mem_map.mpr ⟨q, hq, LinearMap.mulLeft_apply _ _ _⟩
      have hpdiv : divX p ∈ degreeLT F (b - 1) :=
        divX_mem_degreeLT (by rw [show b - 1 + 1 = b by omega]; exact hp)
      have hhD : h ∈ D := by
        simpa using hmemD 1 (by simpa using C_mem_degreeLT (by omega : 0 < b - 1) (1 : F))
      rw [LinearMap.mulLeft_apply, ← X_mul_divX_add p,
        show h * (X * divX p + Polynomial.C (p.coeff 0)) = X * (h * divX p) + p.coeff 0 • h by
          rw [smul_eq_C_mul]
          ring]
      exact B.add_mem (hDX _ (hmemD _ hpdiv)) (B.smul_mem _ (hDB hhD))
  refine ⟨h, hh0, ?_⟩
  rw [hb]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_map_mulLeft hh0, finrank_degreeLT, hb]

/-- The spaces `S + X · S + … + X ^ j · S`, built by adding `X ·` the previous one. -/
noncomputable def shiftSpan (S : Submodule F F[X]) : ℕ → Submodule F F[X]
  | 0 => S
  | j + 1 => shiftSpan S j ⊔ (shiftSpan S j).map (LinearMap.mulLeft F X)

theorem le_shiftSpan (S : Submodule F F[X]) (j : ℕ) : S ≤ shiftSpan S j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans le_sup_left

theorem shiftSpan_le_degreeLT {S : Submodule F F[X]} {r : ℕ} (hS : S ≤ degreeLT F r) (j : ℕ) :
    shiftSpan S j ≤ degreeLT F (r + j) := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    refine sup_le (ih.trans (degreeLT_mono (by omega))) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [LinearMap.mulLeft_apply, ← add_assoc]
    exact X_mul_mem_degreeLT (ih hz)

theorem pow_mul_mem_of_mem_shiftSpan {S T : Submodule F F[X]} {s : ℕ}
    (hST : ∀ f ∈ S, ∀ e ≤ s, X ^ e * f ∈ T) (j : ℕ) :
    ∀ f ∈ shiftSpan S j, ∀ e, e + j ≤ s → X ^ e * f ∈ T := by
  induction j with
  | zero => exact fun f hf e he => hST f hf e (by omega)
  | succ j ih =>
    intro f hf e he
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    rw [LinearMap.mulLeft_apply, mul_add, ← mul_assoc, ← pow_succ]
    exact T.add_mem (ih y hy e (by omega)) (ih w hw (e + 1) (by omega))

/-- **A common multiplier from shift closure**: if `X ^ e · f ∈ T` for every `f ∈ S` and `e ≤ s`,
where `S ⊆ F[X]_{<r}` has codimension at most `δ`, `δ ≤ s` and `δ < r`, then one monic `χ` of
degree at most `δ` has `χ · g ∈ T` for every `g` of degree `< r`. -/
theorem exists_monic_mul_mem {S T : Submodule F F[X]} {r s δ : ℕ} (hS : S ≤ degreeLT F r)
    (hdim : r ≤ finrank F S + δ) (hδs : δ ≤ s) (hδr : δ < r)
    (hST : ∀ f ∈ S, ∀ e ≤ s, X ^ e * f ∈ T) :
    ∃ χ : F[X], χ.Monic ∧ χ.natDegree ≤ δ ∧ ∀ g ∈ degreeLT F r, χ * g ∈ T := by
  classical
  have hA := shiftSpan_le_degreeLT hS
  have hfd : ∀ j, FiniteDimensional F (shiftSpan S j) := fun j =>
    Submodule.finiteDimensional_of_le (hA j)
  have hble : ∀ j, finrank F (shiftSpan S j) ≤ r + j := fun j => by
    have := Submodule.finrank_mono (hA j)
    rwa [finrank_degreeLT] at this
  have hb0 : r - δ ≤ finrank F (shiftSpan S 0) := by
    change r - δ ≤ finrank F S
    omega
  have hS0 : S ≠ ⊥ := fun h0 => by
    rw [h0, finrank_bot] at hdim
    omega
  have hA0 : ∀ j, shiftSpan S j ≠ ⊥ := fun j h0 => hS0 (le_bot_iff.mp (h0 ▸ le_shiftSpan S j))
  -- The first index at which the dimension grows by at most one.
  have hex : ∃ j, finrank F (shiftSpan S (j + 1)) ≤ finrank F (shiftSpan S j) + 1 := by
    by_contra hne
    push Not at hne
    have hlow : ∀ j, finrank F (shiftSpan S 0) + 2 * j ≤ finrank F (shiftSpan S j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => have := hne j; omega
    have := hlow (δ + 1)
    have := hble (δ + 1)
    omega
  set j₀ := Nat.find hex with hj₀
  have hgrow : finrank F (shiftSpan S (j₀ + 1)) ≤ finrank F (shiftSpan S j₀) + 1 :=
    Nat.find_spec hex
  have hlow : ∀ j ≤ j₀, finrank F (shiftSpan S 0) + 2 * j ≤ finrank F (shiftSpan S j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hmin := Nat.find_min hex (show j < j₀ by omega)
      push Not at hmin
      have := ih (by omega)
      omega
  have hj₀δ : j₀ ≤ δ := by
    by_contra hlt
    have := hlow (δ + 1) (by omega)
    have := hble (δ + 1)
    omega
  set b := finrank F (shiftSpan S j₀) with hbdef
  have hbj : r - δ + 2 * j₀ ≤ b := (Nat.add_le_add_right hb0 _).trans (hlow j₀ le_rfl)
  obtain ⟨h, hh0, hAeq⟩ := exists_eq_map_mulLeft_degreeLT (shiftSpan S j₀) (hA j₀) (hA0 j₀) hgrow
  rw [← hbdef] at hAeq
  have hbpos : 0 < b := by omega
  -- The degree of `h`: `h · X ^ (b - 1)` lies in `F[X]_{<r + j₀}`.
  have hhdeg : h.natDegree + (b - 1) < r + j₀ := by
    have hmem : h * X ^ (b - 1) ∈ shiftSpan S j₀ := by
      rw [hAeq]
      refine Submodule.mem_map.mpr ⟨X ^ (b - 1), mem_degreeLT.mpr ?_, LinearMap.mulLeft_apply _ _ _⟩
      rw [degree_X_pow]
      exact_mod_cast (by omega : b - 1 < b)
    have hd := mem_degreeLT.mp (hA j₀ hmem)
    rwa [← natDegree_lt_iff_degree_lt (mul_ne_zero hh0 (pow_ne_zero _ X_ne_zero)),
      natDegree_mul hh0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hd
  -- Every `X ^ e · h · g` with `deg g < b + t` and `e + t + j₀ ≤ s` lies in `T`.
  have hkey : ∀ t, ∀ g ∈ degreeLT F (b + t), ∀ e, e + t + j₀ ≤ s → X ^ e * (h * g) ∈ T := by
    intro t
    induction t with
    | zero =>
      intro g hg e he
      have hmem : h * g ∈ shiftSpan S j₀ := by
        rw [hAeq]
        exact Submodule.mem_map.mpr ⟨g, hg, LinearMap.mulLeft_apply _ _ _⟩
      exact pow_mul_mem_of_mem_shiftSpan hST j₀ _ hmem e (by omega)
    | succ t ih =>
      intro g hg e he
      have hq : divX g ∈ degreeLT F (b + t) := divX_mem_degreeLT hg
      have hc : Polynomial.C (g.coeff 0) ∈ degreeLT F (b + t) := C_mem_degreeLT (by omega) _
      rw [← X_mul_divX_add g,
        show X ^ e * (h * (X * divX g + Polynomial.C (g.coeff 0))) =
          X ^ (e + 1) * (h * divX g) + X ^ e * (h * Polynomial.C (g.coeff 0)) by ring]
      exact T.add_mem (ih _ hq (e + 1) (by omega)) (ih _ hc e (by omega))
  have hmulT : ∀ g ∈ degreeLT F r, h * g ∈ T := fun g hg => by
    have := hkey (s - j₀) g (degreeLT_mono (by omega) hg) 0 (by omega)
    rwa [pow_zero, one_mul] at this
  have hlc : (h.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hh0)
  refine ⟨h * Polynomial.C (h.leadingCoeff)⁻¹, monic_mul_leadingCoeff_inv hh0, ?_, fun g hg => ?_⟩
  · rw [natDegree_mul_C hlc]
    omega
  · rw [mul_assoc, ← smul_eq_C_mul]
    exact hmulT _ ((degreeLT F r).smul_mem _ hg)

/-! ### The weighted pairing on a point set -/

variable {ι : Type*} [DecidableEq ι]

/-- **The Lagrange weights read off the top coefficient**: for `deg Q < |U|`,
`Σ_{j ∈ U} ω_j Q(x_j)` is the coefficient of `X ^ (|U| - 1)` in `Q`. -/
theorem sum_nodalWeight_mul_eval {U : Finset ι} {x : ι → F} (hx : Set.InjOn x U) {Q : F[X]}
    (hQ : Q.degree < U.card) :
    ∑ j ∈ U, Lagrange.nodalWeight U x j * Q.eval (x j) = Q.coeff (U.card - 1) := by
  conv_rhs => rw [Lagrange.eq_interpolate hx hQ]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hc : (Lagrange.basis U x j).coeff (U.card - 1) = Lagrange.nodalWeight U x j := by
    rw [← Lagrange.natDegree_basis hx hj, coeff_natDegree, Lagrange.leadingCoeff_basis hx hj,
      Lagrange.nodalWeight, Finset.prod_inv_distrib]
  rw [coeff_C_mul, hc, mul_comm]

/-- **The weighted pairing on `U`**: `⟨w, f⟩ = Σ_{j ∈ U} ω_j w_j f(x_j)`, with `ω` the Lagrange
weights of the points `x_j`. -/
noncomputable def pairing (U : Finset ι) (x : ι → F) : (ι → F) →ₗ[F] F[X] →ₗ[F] F :=
  LinearMap.mk₂ F (fun w f => ∑ j ∈ U, Lagrange.nodalWeight U x j * w j * f.eval (x j))
    (fun w w' f => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c w f => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun w f f' => by simp only [eval_add, mul_add, Finset.sum_add_distrib])
    (fun c w f => by
      simp only [eval_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

theorem pairing_apply (U : Finset ι) (x : ι → F) (w : ι → F) (f : F[X]) :
    pairing U x w f = ∑ j ∈ U, Lagrange.nodalWeight U x j * w j * f.eval (x j) := by
  rw [pairing, LinearMap.mk₂_apply]

/-- **Agreement with a low-degree polynomial gives orthogonality**: a word agreeing on `U` with a
polynomial of degree `< d` pairs to zero with every polynomial of degree `< |U| - d`. -/
theorem pairing_eq_zero_of_eq_eval {U : Finset ι} {x : ι → F} (hx : Set.InjOn x U)
    {w : ι → F} {d : ℕ} {P f : F[X]} (hP : P.degree < d) (hw : ∀ j ∈ U, w j = P.eval (x j))
    (hf : f.degree < (U.card - d : ℕ)) :
    pairing U x w f = 0 := by
  rw [pairing_apply]
  by_cases hP0 : P = 0
  · exact Finset.sum_eq_zero fun j hj => by rw [hw j hj, hP0, eval_zero, mul_zero, zero_mul]
  by_cases hf0 : f = 0
  · exact Finset.sum_eq_zero fun j _ => by rw [hf0, eval_zero, mul_zero]
  have hPd : P.natDegree < d := (natDegree_lt_iff_degree_lt hP0).mpr hP
  have hfd : f.natDegree < U.card - d := (natDegree_lt_iff_degree_lt hf0).mpr hf
  have hdeg : (P * f).degree < (U.card - 1 : ℕ) := by
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hP0 hf0), natDegree_mul hP0 hf0]
    omega
  rw [show (∑ j ∈ U, Lagrange.nodalWeight U x j * w j * f.eval (x j)) =
      ∑ j ∈ U, Lagrange.nodalWeight U x j * (P * f).eval (x j) from
      Finset.sum_congr rfl fun j hj => by rw [hw j hj, eval_mul, mul_assoc],
    sum_nodalWeight_mul_eval hx (hdeg.trans_le (by exact_mod_cast Nat.sub_le _ _))]
  exact coeff_eq_zero_of_degree_lt hdeg

/-- **Orthogonality gives agreement with a low-degree polynomial**: a word pairing to zero with
every polynomial of degree `< |U| - d` agrees on `U` with a polynomial of degree `< d`. -/
theorem exists_eq_eval_of_pairing_eq_zero {U : Finset ι} {x : ι → F} (hx : Set.InjOn x U)
    {w : ι → F} {d : ℕ} (h : ∀ f : F[X], f.degree < (U.card - d : ℕ) → pairing U x w f = 0) :
    ∃ P : F[X], P.degree < d ∧ ∀ j ∈ U, w j = P.eval (x j) := by
  refine ⟨Lagrange.interpolate U x w, ?_, fun j hj =>
    (Lagrange.eval_interpolate_at_node w hx hj).symm⟩
  set P := Lagrange.interpolate U x w with hPdef
  by_contra hlt
  have hP0 : P ≠ 0 := fun h0 => hlt (by rw [h0, degree_zero]; exact WithBot.bot_lt_coe d)
  have hm1 : d ≤ P.natDegree :=
    not_lt.mp fun h' => hlt ((natDegree_lt_iff_degree_lt hP0).mp h')
  have hm2 : P.natDegree < U.card :=
    (natDegree_lt_iff_degree_lt hP0).mpr (Lagrange.degree_interpolate_lt _ hx)
  set t := U.card - 1 - P.natDegree with ht
  have hX0 : (X : F[X]) ^ t ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdeg : (P * X ^ t).degree < ((U.card : ℕ) : WithBot ℕ) := by
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hP0 hX0), natDegree_mul hP0 hX0,
      natDegree_X_pow]
    omega
  have hz := h (X ^ t) (by rw [degree_X_pow]; exact_mod_cast (by omega : t < U.card - d))
  rw [pairing_apply, show (∑ j ∈ U, Lagrange.nodalWeight U x j * w j * (X ^ t).eval (x j)) =
      ∑ j ∈ U, Lagrange.nodalWeight U x j * (P * X ^ t).eval (x j) from
      Finset.sum_congr rfl fun j hj => by
        rw [eval_mul, hPdef, Lagrange.eval_interpolate_at_node w hx hj, mul_assoc],
    sum_nodalWeight_mul_eval hx hdeg, show U.card - 1 = P.natDegree + t by omega,
    coeff_mul_X_pow, coeff_natDegree] at hz
  exact hP0 (leadingCoeff_eq_zero.mp hz)

end GordieHowe.ErrorLocator
