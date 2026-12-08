-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.ClaimEvaluation

@[expose] public section

/-!
# Shared linear-map projection

The input and output tables have the same Boolean lane index. A single challenge
projects every coordinate with GH's multilinear equality selector. The map and
both endpoint tables are fixed before the challenge is sampled.
-/

namespace GordieHowe.Folding.Projection

open scoped Classical
open GKR.ClaimEvaluation (value)

variable {K : Type} [Field K] {b d m : ℕ}

abbrev Lane (b : ℕ) := Fin b → Bool

/-- The Boolean equality weight used by GH's multilinear extension. -/
def weight (lane : Lane b) (r : Fin b → K) : K :=
  ∏ j, if lane j then r j else 1 - r j

/-- Project a vector table by one shared challenge. -/
def project {n : ℕ} (T : Lane b → Fin n → K) (r : Fin b → K) : Fin n → K :=
  ∑ lane, weight lane r • T lane

/-- A linear map commutes with the common projection. -/
theorem map_project (A : (Fin d → K) →ₗ[K] (Fin m → K))
    (X : Lane b → Fin d → K) (r : Fin b → K) :
    A (project X r) = project (fun lane => A (X lane)) r := by
  simp [project, map_sum, map_smul]

/-- Completeness of the shared map check, for any number of lane bits. -/
theorem complete (A : (Fin d → K) →ₗ[K] (Fin m → K))
    (X : Lane b → Fin d → K) (Y : Lane b → Fin m → K)
    (h : ∀ lane, Y lane = A (X lane)) (r : Fin b → K) :
    project Y r = A (project X r) := by
  rw [map_project]
  unfold project
  apply Finset.sum_congr rfl
  intro lane _
  rw [h lane]

/-- The coordinate tested by the vector check is the GH multilinear
extension of that coordinate's residual table. -/
theorem residual_value (A : (Fin d → K) →ₗ[K] (Fin m → K))
    (X : Lane b → Fin d → K) (Y : Lane b → Fin m → K)
    (i : Fin m) (r : Fin b → K) :
    value (fun lane => Y lane i - (A (X lane)) i) r =
      (project Y r - A (project X r)) i := by
  rw [map_project]
  simp only [value, project, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro lane _
  simp only [weight]
  ring

/-- If one bound output coordinate is incorrect, the vector check can pass
on at most a `b / |K|` fraction of uniform challenges. This also covers
`b = 0` and fields of any finite cardinality. -/
theorem false_accept_count [Fintype K]
    (A : (Fin d → K) →ₗ[K] (Fin m → K))
    (X : Lane b → Fin d → K) (Y : Lane b → Fin m → K)
    (hbad : ∃ lane i, Y lane i ≠ (A (X lane)) i) :
    (Finset.univ.filter fun r : Fin b → K => project Y r = A (project X r)).card *
        Fintype.card K ≤ b * Fintype.card K ^ b := by
  obtain ⟨lane, i, hi⟩ := hbad
  let residual : Lane b → K := fun lane => Y lane i - (A (X lane)) i
  have hne : ∃ lane, residual lane ≠ 0 :=
    ⟨lane, sub_ne_zero.mpr hi⟩
  have hsubset :
      (Finset.univ.filter fun r : Fin b → K => project Y r = A (project X r)) ⊆
        (Finset.univ.filter fun r : Fin b → K => value residual r = 0) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [residual_value]
    simp [hr]
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsubset)).trans
    (GKR.ClaimEvaluation.evaluation_count residual hne)

/-- The lane-level formulation exposes the bound input/output promise:
one endpoint pair fails the map relation. -/
theorem false_accept_count_of_bad_lane [Fintype K]
    (A : (Fin d → K) →ₗ[K] (Fin m → K))
    (X : Lane b → Fin d → K) (Y : Lane b → Fin m → K)
    (hbad : ∃ lane, Y lane ≠ A (X lane)) :
    (Finset.univ.filter fun r : Fin b → K => project Y r = A (project X r)).card *
        Fintype.card K ≤ b * Fintype.card K ^ b := by
  apply false_accept_count A X Y
  obtain ⟨lane, hne⟩ := hbad
  by_contra h
  push Not at h
  apply hne
  funext i
  exact h lane i

end GordieHowe.Folding.Projection
