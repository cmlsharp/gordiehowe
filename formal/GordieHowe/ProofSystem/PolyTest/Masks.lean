-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Decoded
public import GordieHowe.ProofSystem.PolyTest.Constraint
public import GordieHowe.ProofSystem.Ligero.AgreementThreshold
public import GordieHowe.Foundations.Algebra.GaussianElimination
public import GordieHowe.ProofSystem.Ligero.MaskRow.Basic

@[expose] public section

/-!
# The uniform laws of the polynomial opening test's simulations

* the uniform laws the simulations compose (`uniform_pair`, `uniform_of_equiv`,
  `uniform_coeff_ofCoeffs_add`, `uniform_coeff_interpolate_add`);
* the prepared linear system has no coefficient on a row placed with no cell
  (`coeff_formSystem_eq_zero_of_free`).
-/

namespace GordieHowe.PolyTest

open IOP Polynomial
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)

variable {F : Type} [Field F] {N R : ℕ}

/-! ### Uniform laws -/

open IOP in
/-- **A uniform first component and, for each of its coins, a uniform second component** give a
uniform pair. -/
theorem uniform_pair {R₁ R₂ V₁ V₂ : Type} [Fintype R₁] [Fintype R₂] [Nonempty R₁] [Nonempty R₂]
    [Fintype V₁] [Nonempty V₁] [Fintype V₂] [Nonempty V₂] {f₁ : R₁ → V₁}
    {f₂ : R₁ → R₂ → V₂} (h₁ : Uniform f₁) (h₂ : ∀ r, Uniform (f₂ r)) :
    Uniform fun r : R₁ × R₂ => (f₁ r.1, f₂ r.1 r.2) := by
  have h := IdentDistrib.dependent (g₂ := fun _ => (id : V₂ → V₂)) h₁ h₂
  exact h

open IOP in
/-- Uniformity transported along bijections of the coins and of the values. -/
theorem uniform_of_equiv {R R' V V' : Type} [Fintype R] [Fintype R'] [Nonempty R] [Nonempty R']
    [Fintype V] [Fintype V'] [Nonempty V] [Nonempty V'] (e : R ≃ R') (e' : V ≃ V') {f : R → V}
    (h : Uniform fun r' => e' (f (e.symm r'))) : Uniform f := by
  have h1 : f =ᵈ (fun r' => f (e.symm r')) := IdentDistrib.of_equiv e fun r => by simp
  have h2 := h.comp e'.symm
  have h3 : (e'.symm ∘ (id : V' → V')) =ᵈ (id : V → V) :=
    IdentDistrib.of_equiv e'.symm fun _ => rfl
  refine h1.trans (IdentDistrib.trans ?_ h3)
  convert h2 using 1
  funext r'
  simp

open IOP in
/-- **The coefficients of a uniform polynomial plus a fixed one are uniform**: `f*` masks `H1`. -/
theorem uniform_coeff_ofCoeffs_add [Fintype F] {n : ℕ} (Q : F[X]) :
    Uniform fun f : Fin n → F => fun e : Fin n => (ofCoeffs f + Q).coeff e := by
  have : (fun f : Fin n → F => fun e : Fin n => (ofCoeffs f + Q).coeff e) =
      fun f => f + fun e : Fin n => Q.coeff e := by
    funext f e
    simp [Polynomial.coeff_add, RSCode.BerlekampWelch.coeff_ofCoeffs]
  rw [this]
  exact Uniform.add_const _

open IOP in
/-- **The coefficients of the interpolant of uniform values plus a fixed polynomial are
uniform**: `φ` masks `H2`. -/
theorem uniform_coeff_interpolate_add [Fintype F] {n : ℕ} {nodes : Fin n → F}
    (hinj : Function.Injective nodes) (Q : F[X]) :
    Uniform fun φ : Fin n → F => fun e : Fin n =>
      (LigeroInterpolation.interpolate nodes φ + Q).coeff e := by
  let φhom : (Fin n → F) →+ (Fin n → F) :=
    { toFun := fun φ e => (LigeroInterpolation.interpolate nodes φ).coeff e
      map_zero' := by funext e; simp
      map_add' := fun _ _ => by funext e; simp [Polynomial.coeff_add] }
  have hsurj : Function.Surjective φhom := by
    intro c
    refine ⟨fun j => (ofCoeffs c).eval (nodes j), ?_⟩
    funext e
    change (LigeroInterpolation.interpolate nodes fun j => (ofCoeffs c).eval (nodes j)).coeff e = _
    rw [LigeroInterpolation.interpolate_eval_nodes hinj
      (RSCode.BerlekampWelch.degree_ofCoeffs_lt c)]
    exact RSCode.BerlekampWelch.coeff_ofCoeffs c e
  have := Uniform.of_surjective φhom hsurj (fun e => Q.coeff e)
  convert this using 1
  funext φ e
  simp [φhom, Polynomial.coeff_add]


variable {C : RSCode F N} {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
variable {ι Q : Type} [Fintype ι] [Fintype Q]

/-- **A row placed with no cell has no constraint coefficient** in the prepared linear system. -/
theorem coeff_formSystem_eq_zero_of_free {Lin : Type} [Fintype Lin] {nL : ℕ}
    (A : Ligero.Preparation.Placement C P ι Q) (products : Ligero.Routing.ProductLayout ι Q)
    (index : Fin nL ≃ Ligero.Routing.PreparedRow Lin Q) (rows : Lin → AffineForm F ι)
    {row : Fin (R + 1)} (h : ∀ z, (A.location z).1 ≠ row) (l : Fin nL) (j : Fin C.k) :
    (Ligero.Preparation.formSystem A products index rows).coeff l row j = 0 := by
  rw [Ligero.Preparation.formSystem_eq]
  exact Ligero.Preparation.coeffAt_zero_of_unoccupied _ _ row j
    fun i heq => h i (congrArg Prod.fst heq)

end GordieHowe.PolyTest
