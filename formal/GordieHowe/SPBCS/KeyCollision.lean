-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ToMathlib.UniformFunction
public import GordieHowe.Foundations.ToMathlib.PMFUnion
public import GordieHowe.SPBCS.Extraction.Transcript

/-!
# Key collisions of a uniform function at distinct inputs

Zero knowledge reprograms the oracle at the `xof` inputs of keys read from a uniform function
(lazy sampling, `tvDist_lazy_le`), which needs the keys distinct. For any finite family of inputs
that are pairwise distinct, are read off the function only at points the family itself avoids, and
whose keys are a uniform image of the function's answers, two keys coincide with probability at
most `C(n, 2) / |Z|` over `n` inputs (`prob_not_injective_le`). For keys of `k` bytes this is
`keyCollision n k` (`prob_not_injective_le_keyCollision`).

The statements hold for any index type, so they serve the challenges and the attempts of the honest
search (`AttIdx`) alike.
-/

@[expose] public section

namespace GordieHowe.SPBCS

open GordieHowe.QROM

variable {ι A Y Z : Type} [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] [Fintype Y]
  [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- The ordered pairs of a linear order number at most `C(n, 2)`. -/
theorem card_lt_pairs_le :
    Fintype.card {q : ι × ι // q.1 < q.2} ≤ (Fintype.card ι).choose 2 := by
  classical
  rw [← Finset.card_univ (α := ι), ← Finset.card_powersetCard 2 (Finset.univ : Finset ι),
    ← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun q => ⟨{q.1.1, q.1.2}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
      Finset.card_pair q.2.ne⟩⟩) fun q q' h => ?_
  have h' : ({q.1.1, q.1.2} : Finset ι) = {q'.1.1, q'.1.2} := congrArg Subtype.val h
  have hmin := congrArg (fun s : Finset ι => s.min) h'
  have hmax := congrArg (fun s : Finset ι => s.max) h'
  simp only [Finset.min_insert, Finset.min_singleton, Finset.max_insert, Finset.max_singleton]
    at hmin hmax
  rw [min_eq_left (WithTop.coe_le_coe.2 q.2.le), min_eq_left (WithTop.coe_le_coe.2 q'.2.le)]
    at hmin
  rw [max_eq_right (WithBot.coe_le_coe.2 q.2.le), max_eq_right (WithBot.coe_le_coe.2 q'.2.le)]
    at hmax
  exact Subtype.ext (Prod.ext (WithTop.coe_injective hmin) (WithBot.coe_injective hmax))

/-- **The keys at distinct inputs collide with probability at most `C(n, 2) / |Z|`**: the inputs
`a F i` of a uniform function `F` are pairwise distinct, avoid the points `p` and are read off `F`
only at the points `p` (`hloc`), and the keys are `g` of the answers, with `g` of a uniform answer
uniform. -/
theorem prob_not_injective_le (g : Y → Z)
    (hg : (PMF.uniformOfFintype Y).map g = PMF.uniformOfFintype Z) (p : A → Prop)
    [DecidablePred p] (a : (A → Y) → ι → A)
    (hloc : ∀ F F', (∀ b, p b → F b = F' b) → a F = a F') (hp : ∀ F i, ¬ p (a F i))
    (hinj : ∀ F, Function.Injective (a F)) :
    ((PMF.uniformOfFintype (A → Y)).toOuterMeasure
        {F | ¬ Function.Injective fun i => g (F (a F i))}).toReal ≤
      ((Fintype.card ι).choose 2 : ℝ) / Fintype.card Z := by
  classical
  have hfin : ∀ s, (PMF.uniformOfFintype (A → Y)).toOuterMeasure s ≠ ⊤ := fun s => by
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  have hpair : ∀ q : {q : ι × ι // q.1 < q.2},
      ((PMF.uniformOfFintype (A → Y)).toOuterMeasure
        {F | g (F (a F q.1.1)) = g (F (a F q.1.2))}).toReal = (Fintype.card Z : ℝ)⁻¹ := fun q =>
    prob_comp_eq_comp_of_local g hg p (a := fun F => a F q.1.1) (b := fun F => a F q.1.2)
      (fun F F' h => ⟨congrFun (hloc F F' h) _, congrFun (hloc F F' h) _⟩)
      (fun F => hp F _) (fun F => hp F _) (fun F => (hinj F).ne q.2.ne)
  have hset : {F : A → Y | ¬ Function.Injective fun i => g (F (a F i))} ⊆
      ⋃ q : {q : ι × ι // q.1 < q.2}, {F | g (F (a F q.1.1)) = g (F (a F q.1.2))} := by
    intro F hF
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hF
    obtain ⟨i, j, heq, hne⟩ := hF
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨(i, j), h⟩, heq⟩
    · exact ⟨⟨(j, i), h⟩, heq.symm⟩
  calc _ ≤ ((PMF.uniformOfFintype (A → Y)).toOuterMeasure (⋃ q : {q : ι × ι // q.1 < q.2},
          {F | g (F (a F q.1.1)) = g (F (a F q.1.2))})).toReal :=
        ENNReal.toReal_mono (hfin _) (MeasureTheory.measure_mono hset)
    _ ≤ ∑ q : {q : ι × ι // q.1 < q.2}, ((PMF.uniformOfFintype (A → Y)).toOuterMeasure
          {F | g (F (a F q.1.1)) = g (F (a F q.1.2))}).toReal :=
        PMF.toReal_toOuterMeasure_iUnion_le _ _
    _ = Fintype.card {q : ι × ι // q.1 < q.2} * (Fintype.card Z : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl fun q _ => hpair q, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ ((Fintype.card ι).choose 2 : ℝ) / Fintype.card Z := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_lt_pairs_le) (by positivity)

/-- **The keys of `k` bytes at distinct inputs collide with probability at most
`keyCollision n k`** over `n` inputs (`prob_not_injective_le`). -/
theorem prob_not_injective_le_keyCollision {k : ℕ} (g : Y → Digest k)
    (hg : (PMF.uniformOfFintype Y).map g = PMF.uniformOfFintype (Digest k)) (p : A → Prop)
    [DecidablePred p] (a : (A → Y) → ι → A)
    (hloc : ∀ F F', (∀ b, p b → F b = F' b) → a F = a F') (hp : ∀ F i, ¬ p (a F i))
    (hinj : ∀ F, Function.Injective (a F)) :
    ((PMF.uniformOfFintype (A → Y)).toOuterMeasure
        {F | ¬ Function.Injective fun i => g (F (a F i))}).toReal ≤
      (keyCollision (Fintype.card ι) k).toReal := by
  refine (prob_not_injective_le g hg p a hloc hp hinj).trans_eq ?_
  rw [keyCollision, ENNReal.toReal_div, Out.card_digest]
  push_cast
  rfl

end GordieHowe.SPBCS
