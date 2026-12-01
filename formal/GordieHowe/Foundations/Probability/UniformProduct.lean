-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Probability.Probability
public import Mathlib.Data.Fintype.Pi

public section

/-!
# Independent coordinates of a uniform draw

The coordinates of a uniform element of a product are independent.

- `probUniform_prod_and`: on `A × B`, an event on the first coordinate and an event on the second
  hold together with the product of their probabilities.
- `probUniform_pi_forall`: on `∀ k, X k`, events on the coordinates hold together with the product
  of their probabilities.
- `probUniform_pi_and`: on `∀ k, X k`, an event on coordinate `i` and an event on coordinate
  `j ≠ i` hold together with the product of their probabilities.
- `probUniform_prod_and_le`, `probUniform_pi_and_le`: the product of two marginal bounds bounds the
  joint probability.
-/

namespace GordieHowe.IOP

open scoped ENNReal NNReal

/-- **Independent coordinates of a uniform pair**: for `c` uniform in `A × B`, the probability that
`p c.1` and `q c.2` both hold is the product of the probabilities of `p` and of `q`. -/
theorem probUniform_prod_and {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (p : A → Prop) (q : B → Prop) :
    Pr[c ← (A × B) : p c.1 ∧ q c.2] = Pr[a ← A : p a] * Pr[b ← B : q b] := by
  classical
  rw [probUniform_eq_card_div, probUniform_eq_card_div, probUniform_eq_card_div]
  have hfilter : (Finset.univ.filter fun c : A × B => p c.1 ∧ q c.2) =
      (Finset.univ.filter p) ×ˢ (Finset.univ.filter q) := by
    ext c
    simp
  rw [hfilter, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp)]
  ring

/-- **Independent coordinates of a uniform tuple**: for `c` uniform in `∀ k, X k`, the probability
that `P k (c k)` holds at every `k` is the product over `k` of the probabilities of `P k`. -/
theorem probUniform_pi_forall {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] (P : ∀ k, X k → Prop) :
    Pr[c ← (∀ k, X k) : ∀ k, P k (c k)] = ∏ k, Pr[x ← X k : P k x] := by
  classical
  rw [probUniform_eq_card_div]
  simp only [probUniform_eq_card_div]
  have hfilter : (Finset.univ.filter fun c : ∀ k, X k => ∀ k, P k (c k)) =
      Fintype.piFinset fun k => Finset.univ.filter (P k) := by
    ext c
    simp
  rw [hfilter, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  simp only [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro k _ l _ _
  exact Or.inl (by simp)

/-- **Two coordinates of a uniform tuple**: for `c` uniform in `∀ k, X k` and `i ≠ j`, the
probability that `E₁ (c i)` and `E₂ (c j)` both hold is the product of the probabilities of `E₁`
on `X i` and of `E₂` on `X j`. -/
theorem probUniform_pi_and {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] {i j : ι} (hij : i ≠ j) (E₁ : X i → Prop)
    (E₂ : X j → Prop) :
    Pr[c ← (∀ k, X k) : E₁ (c i) ∧ E₂ (c j)] = Pr[x ← X i : E₁ x] * Pr[x ← X j : E₂ x] := by
  let P : ∀ k, X k → Prop := fun k x =>
    if h : k = i then E₁ (cast (congrArg X h) x)
    else if h' : k = j then E₂ (cast (congrArg X h') x) else True
  have hP : ∀ c : ∀ k, X k, (∀ k, P k (c k)) ↔ E₁ (c i) ∧ E₂ (c j) := by
    intro c
    constructor
    · intro h
      have h1 := h i
      have h2 := h j
      simp only [P, ↓reduceDIte, hij.symm, cast_eq] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ k
      simp only [P]
      split_ifs with hi hj
      · subst hi
        simpa using h1
      · subst hj
        simpa using h2
  have hevent : Pr[c ← (∀ k, X k) : E₁ (c i) ∧ E₂ (c j)] =
      Pr[c ← (∀ k, X k) : ∀ k, P k (c k)] := by
    congr 1
    funext c
    exact propext (hP c).symm
  rw [hevent, probUniform_pi_forall, Fintype.prod_eq_mul_prod_compl i,
    Finset.prod_eq_single_of_mem j (by simpa using hij.symm)]
  · have hi : Pr[x ← X i : P i x] = Pr[x ← X i : E₁ x] := by
      congr 1
      funext x
      simp [P]
    have hj : Pr[x ← X j : P j x] = Pr[x ← X j : E₂ x] := by
      congr 1
      funext x
      simp [P, hij.symm]
    rw [hi, hj]
  · intro k hk hkj
    have hki : k ≠ i := by simpa using hk
    have hk1 : Pr[x ← X k : P k x] = Pr[_x ← X k : True] := by
      congr 1
      funext x
      simp [P, hki, hkj]
    rw [hk1]
    exact (PMF.uniformOfFintype (X k)).toOuterMeasure_apply_eq_one_iff _ |>.mpr (by
      intro x _
      trivial)

/-- **The product of two marginal bounds on a uniform pair**: if `Pr[p] ≤ ε₁` on `A` and
`Pr[q] ≤ ε₂` on `B`, then for `c` uniform in `A × B`, `p c.1 ∧ q c.2` holds with probability at
most `ε₁ * ε₂`. -/
theorem probUniform_prod_and_le {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {p : A → Prop} {q : B → Prop} {ε₁ ε₂ : ℝ≥0} (hp : Pr[a ← A : p a] ≤ ε₁)
    (hq : Pr[b ← B : q b] ≤ ε₂) :
    Pr[c ← (A × B) : p c.1 ∧ q c.2] ≤ ((ε₁ * ε₂ : ℝ≥0) : ℝ≥0∞) := by
  rw [probUniform_prod_and, ENNReal.coe_mul]
  exact mul_le_mul' hp hq

/-- **The product of two marginal bounds on two coordinates of a uniform tuple**: for `i ≠ j`, if
`Pr[E₁] ≤ ε₁` on `X i` and `Pr[E₂] ≤ ε₂` on `X j`, then for `c` uniform in `∀ k, X k`,
`E₁ (c i) ∧ E₂ (c j)` holds with probability at most `ε₁ * ε₂`. -/
theorem probUniform_pi_and_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] {i j : ι} (hij : i ≠ j) {E₁ : X i → Prop}
    {E₂ : X j → Prop} {ε₁ ε₂ : ℝ≥0} (h₁ : Pr[x ← X i : E₁ x] ≤ ε₁)
    (h₂ : Pr[x ← X j : E₂ x] ≤ ε₂) :
    Pr[c ← (∀ k, X k) : E₁ (c i) ∧ E₂ (c j)] ≤ ((ε₁ * ε₂ : ℝ≥0) : ℝ≥0∞) := by
  rw [probUniform_pi_and hij, ENNReal.coe_mul]
  exact mul_le_mul' h₁ h₂

end GordieHowe.IOP
