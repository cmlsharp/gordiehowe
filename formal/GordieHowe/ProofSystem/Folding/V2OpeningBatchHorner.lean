-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Native coefficient-first batch evaluation

`LigeroCommon::horner_points` initializes from the last coefficient and
steps down to the constant term. This recursion has the same arithmetic
order at one point. The theorem links it to `V2OpeningEquations.batchRow`,
the coefficient used by the quadratic omitted-row circuit. Signed A/H row
indices are `row * (polyS+1) + coefficient` in `batchOf`.
-/

namespace GordieHowe.Folding.V2OpeningBatchHorner

open V2OpeningEquations V2SignedOpeningPair

variable {K : Type} [Field K]

def horner : (m : ℕ) → (Fin m → K) → K → K
  | 0, _, _ => 0
  | m+1, b, y => b 0 + y * horner m (fun i => b i.succ) y

theorem horner_eq_sum (m : ℕ) (b : Fin m → K) (y : K) :
    horner m b y = ∑ i : Fin m, b i * y^i.val := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
      rw [horner, Fin.sum_univ_succ, ih, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem horner_eq_batchRow {s : ℕ} (b : Fin (s+1) → K) (y : K) :
    horner (s+1) b y = batchRow b y := horner_eq_sum (s+1) b y

/-- Native A row-major coefficient extraction and Horner evaluation. -/
theorem a_batch_horner (v : Fin ((2+29)*(17+1)) → GoldilocksExt2)
    (r : Fin (2+29)) (y : GoldilocksExt2) :
    horner 18 (fun j => v (rowIndex r j)) y =
      batchRow (fun j => v (rowIndex r j)) y :=
  horner_eq_batchRow _ _

/-- Native H uses the same coefficient order with 30 coefficients per row. -/
theorem h_batch_horner (v : Fin ((2+53)*(29+1)) → GF2_128)
    (r : Fin (2+53)) (y : GF2_128) :
    horner 30 (fun j => v (rowIndex r j)) y =
      batchRow (fun j => v (rowIndex r j)) y :=
  horner_eq_batchRow _ _

end GordieHowe.Folding.V2OpeningBatchHorner
