-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Probability.AffineConditionCount
public import GordieHowe.Foundations.Probability.Probability

public section

/-!
# A nonzero linear form at a uniform point

For a nonzero coefficient vector `d : σ → F`, the linear form `r ↦ Σ_s r_s d_s` vanishes at a
uniform `r : σ → F` with probability at most `1/|F|` (`probUniform_linearForm_eq_zero_le`). This
is the probability form of `card_affine_le` at constant term `0`.
-/

namespace GordieHowe.IOP

open scoped ENNReal NNReal

/-- **A nonzero linear form vanishes at a uniform point with probability at most `1/|F|`**: for
`d : σ → F` with `d ≠ 0` and `r` uniform in `σ → F`, `Σ_s r_s d_s = 0` holds with probability at
most `1/|F|`. -/
theorem probUniform_linearForm_eq_zero_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {σ : Type} [Fintype σ] [DecidableEq σ] {d : σ → F} (hd : d ≠ 0) :
    Pr[r ← (σ → F) : ∑ s, r s * d s = 0] ≤ ((1 / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨k₀, hk⟩ := Function.ne_iff.mp hd
  rw [← card_le_iff_probUniform_le]
  simpa using card_affine_le (0 : F) d k₀ hk

end GordieHowe.IOP
