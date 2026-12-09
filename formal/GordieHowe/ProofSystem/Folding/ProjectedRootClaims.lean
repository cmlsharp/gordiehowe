-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ProjectedQuadratics

@[expose] public section

/-!
# Checking the projected linear maps in the first code switch

Only the fixed local quadratic equations enter GKR. Each projected output
coordinate is already an affine form on the committed message. Append these
forms to the first switch alongside the other openings. GKR's circuit,
schedule and pad layout therefore stay fixed across all projection points.
-/

namespace GordieHowe.Folding.ProjectedRootClaims

open GKRClaims ProjectedQuadratics SwitchLink
open scoped Classical
variable {K : Type} [Field K] {k b n : ℕ}
  (C : Batch K (Coordinate k) b) (r : Fin b → K)

abbrev Index := (s : Fin C.sites) × Fin (C.site s).outputs

/-- Consecutive output rows of each public map, in insertion order. -/
noncomputable def indexOrder : Index C ≃ Fin (Fintype.card (Index C)) :=
  finSigmaFinEquiv.trans (finCongr (by simp [Index]))

theorem indexOrder_val (t : Index C) : (indexOrder C t).val =
    (∑ i : Fin t.1, (C.site (Fin.castLE t.1.2.le i)).outputs) + t.2 :=
  finSigmaFinEquiv_apply t

noncomputable def opening (j : Fin (Fintype.card (Index C))) : Claim K k 16 :=
  let t := (indexOrder C).symm j
  ofAffine ((C.site t.1).residual r t.2)

noncomputable def combined (extra : Fin n → Claim K k 16) :
    Fin (Fintype.card (Index C) + n) → Claim K k 16 :=
  Fin.addCases (opening C r) extra

/-- Transposing a public map once gives the coefficients on all lane
inputs. The caller can use the dual of its fast interpolation transform. -/
def transpose {d t : ℕ} (A : (Fin d → K) →ₗ[K] (Fin t → K)) (u : Fin t → K) (i : Fin d) : K :=
  ∑ j, u j * A (Pi.single i 1) j

theorem transpose_dot {d t : ℕ} (A : (Fin d → K) →ₗ[K] (Fin t → K))
    (u : Fin t → K) (v : Fin d → K) : (∑ j, u j * A v j) = ∑ i, transpose A u i * v i := by
  have h (j : Fin t) : A v j = ∑ i, v i * A (Pi.single i 1) j := by
    have he := congrArg (fun z => A z j) (pi_eq_sum_univ' v)
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [transpose,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted_residual (site : Site K (Coordinate k) b) (u : Fin site.outputs → K)
    (a : Coordinate k → K) :
    (∑ j, u j * (site.residual r j).eval a) =
      (∑ j, u j * Projection.project (values site.output a) r j) -
      ∑ i, transpose site.op u i * Projection.project (values site.input a) r i := by
  simp only [Site.eval_residual,mul_sub,Finset.sum_sub_distrib,transpose_dot]

theorem holds_openings (M : Message K k 16) :
    (∀ j, (opening C r j).Holds M) ↔ ∀ s,
      Projection.project (values (C.site s).output (assignment M)) r =
        (C.site s).op (Projection.project (values (C.site s).input (assignment M)) r) := by
  constructor
  · intro h s
    funext j
    have all (t : Index C) : (ofAffine ((C.site t.1).residual r t.2)).Holds M := by
      obtain ⟨j,hj⟩ := (indexOrder C).symm.surjective t
      subst t
      exact h j
    simpa only [holds_ofAffine,Site.eval_residual,sub_eq_zero] using all ⟨s,j⟩
  · intro h j
    let t := (indexOrder C).symm j
    exact (holds_ofAffine _ M).mpr (by rw [Site.eval_residual, h t.1, sub_self])

theorem checked_iff (extra : Fin n → Claim K k 16) (M : Message K k 16) :
    (C.localEquations.Holds (assignment M) ∧ ∀ i, (combined C r extra i).Holds M) ↔
      ((C.system r).Holds (assignment M) ∧ ∀ j, (extra j).Holds M) := by
  rw [Batch.holds_iff, ← holds_openings]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨⟨hc,fun j => by simpa [combined] using h (Fin.castAdd n j)⟩,
      fun j => by simpa [combined] using h (Fin.natAdd _ j)⟩
  · rintro ⟨⟨hc,ho⟩,he⟩
    refine ⟨hc,fun i => ?_⟩
    induction i using Fin.addCases with
    | left i => simpa only [combined, Fin.addCases_left] using ho i
    | right i => simpa only [combined, Fin.addCases_right] using he i

end GordieHowe.Folding.ProjectedRootClaims
