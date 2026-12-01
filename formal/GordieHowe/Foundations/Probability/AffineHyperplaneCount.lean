-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Probability.AffineConditionCount
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The size of an affine hyperplane

An affine condition `c + Σ_s v_s e_s = 0` with a nonzero coefficient `e k₀` holds at exactly
`|F| ^ (|σ| − 1)` vectors `v : σ → F` (`card_affine_eq`): the coordinate `k₀` is determined by the
others, which are free.
-/

namespace GordieHowe

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **An affine condition with a nonzero coefficient holds at exactly `|F| ^ (|σ| − 1)`
vectors.** -/
theorem card_affine_eq {σ : Type} [Fintype σ] [DecidableEq σ] (c : F) (e : σ → F) (k₀ : σ)
    (hk : e k₀ ≠ 0) :
    (Finset.univ.filter fun v : σ → F => c + ∑ s, v s * e s = 0).card =
      Fintype.card F ^ (Fintype.card σ - 1) := by
  have hsplit : ∀ v : σ → F,
      ∑ s, v s * e s = v k₀ * e k₀ + ∑ s : {s // s ≠ k₀}, v s * e s := fun v => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    congr 1
    exact Finset.sum_subtype _ (fun s => by simp) _
  let S : ({s // s ≠ k₀} → F) → F := fun g => ∑ t : {t // t ≠ k₀}, g t * e t
  let ext : ({s // s ≠ k₀} → F) → σ → F := fun g s =>
    if h : s = k₀ then -(c + S g) / e k₀ else g ⟨s, h⟩
  have hS : ∀ g, ∑ s : {s // s ≠ k₀}, ext g s * e s = S g := fun g =>
    Finset.sum_congr rfl fun s _ => by simp only [ext, s.2, ↓reduceDIte, not_false_eq_true]
  have hext : ∀ g, c + ∑ s, ext g s * e s = 0 := fun g => by
    rw [hsplit, hS]
    simp only [ext, ↓reduceDIte]
    rw [div_mul_cancel₀ _ hk]
    ring
  have hleft : ∀ v : {v : σ → F // c + ∑ s, v s * e s = 0}, ext (fun s => v.1 s) = v.1 := by
    intro v
    funext s
    by_cases h : s = k₀
    · subst h
      have hv := v.2
      rw [hsplit] at hv
      simp only [ext, ↓reduceDIte, S]
      rw [div_eq_iff hk]
      linear_combination -hv
    · simp only [ext, h, ↓reduceDIte, not_false_eq_true]
  let E : {v : σ → F // c + ∑ s, v s * e s = 0} ≃ ({s // s ≠ k₀} → F) :=
    ⟨fun v s => v.1 s, fun g => ⟨ext g, hext g⟩, fun v => Subtype.ext (hleft v),
      fun g => funext fun s => by simp only [ext, s.2, ↓reduceDIte, not_false_eq_true]⟩
  calc (Finset.univ.filter fun v : σ → F => c + ∑ s, v s * e s = 0).card
      = Fintype.card {v : σ → F // c + ∑ s, v s * e s = 0} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({s // s ≠ k₀} → F) := Fintype.card_congr E
    _ = Fintype.card F ^ (Fintype.card σ - 1) := by
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end GordieHowe
